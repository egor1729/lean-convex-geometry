/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnPosition
public import ConvexGeom.IntegralInequalities.GeometricBrascampLieb

import ConvexGeom.Metric.Polarity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Gaussian Brascamp–Lieb Constant, Necessity, and Critical-Subspace Factorization

This module provides the positive-definite operator calculus, Gaussian constant definition,
Gaussian exhaustion optimality (Lieb 1990), Bennett–Carbery–Christ–Tao (2008) necessity
conditions, and critical-subspace factorization underlying the general (higher-rank,
non-geometric) Brascamp–Lieb inequality in `ConvexGeom.IntegralInequalities.GeneralBrascampLieb`.

## Main definitions

* `ConvexGeom.IsPosDef`: symmetric strictly positive-definite endomorphism `A : V →ₗ[ℝ] V`.
* `ConvexGeom.brascampLiebDatumOp`: quadratic-form operator `∑ i, c i • (B_i^* A_i B_i)`.
* `ConvexGeom.brascampLiebGaussianConst`: the Gaussian Brascamp–Lieb constant
  `BL_g(B, c) : ℝ≥0∞` defined as the supremum over tuples of positive-definite endomorphisms.

## Main statements

* `ConvexGeom.IsPosDef.det_le_prod_inner`: Hadamard's inequality for positive-definite operators.
* `ConvexGeom.brascampLiebGaussianConst_le`: Gaussian exhaustion optimality (Lieb's lower bound).
* `ConvexGeom.brascampLiebGaussianConst_eq_one_of_geometric`: for a geometric Brascamp–Lieb datum,
  `brascampLiebGaussianConst B c = 1`.
* `ConvexGeom.sum_mul_finrank_of_brascampLiebGaussianConst_lt_top` and
  `ConvexGeom.finrank_le_sum_map_of_brascampLiebGaussianConst_lt_top`: necessity of the BCCT
  scaling and subspace dimension inequalities.
* `ConvexGeom.brascampLiebGaussianConst_mul_le_of_critical` and
  `ConvexGeom.lintegral_prod_rpow_le_of_subspace_split`: critical-subspace factorization.

## References

* [E. H. Lieb, *Gaussian kernels have only Gaussian maximizers*][lieb1990].
* [J. Bennett, A. Carbery, M. Christ, and T. Tao, *The Brascamp–Lieb inequalities: finiteness,
  structure and extremals*][bcct2008].
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology BigOperators

namespace ConvexGeom

public section

/-! ### 1. Positive-Definite Operators, Spectral Calculus, Hadamard, and Subspace Splitting -/

section PosDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A linear endomorphism `A : V →ₗ[ℝ] V` is symmetric and strictly positive definite. -/
@[expose]
def IsPosDef (A : V →ₗ[ℝ] V) : Prop :=
  A.IsSymmetric ∧ ∀ x : V, x ≠ 0 → 0 < ⟪A x, x⟫

lemma IsPosDef.isSymmetric {A : V →ₗ[ℝ] V} (hA : IsPosDef A) : A.IsSymmetric := hA.1

lemma IsPosDef.inner_pos {A : V →ₗ[ℝ] V} (hA : IsPosDef A) {x : V} (hx : x ≠ 0) :
    0 < ⟪A x, x⟫ := hA.2 x hx

lemma IsPosDef.inner_nonneg {A : V →ₗ[ℝ] V} (hA : IsPosDef A) (x : V) :
    0 ≤ ⟪A x, x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hA.2 x hx).le

lemma finset_prod_rpow {α : Type*} {s : Finset α} {f : α → ℝ} {r : ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma det_nonneg_of_isSymmetric_nonneg [FiniteDimensional ℝ V]
    {T : V →ₗ[ℝ] V} (hTsym : T.IsSymmetric) (hTnn : ∀ x : V, 0 ≤ ⟪T x, x⟫) :
    0 ≤ LinearMap.det T := by
  rw [isSymmetric_det_eq_prod_eigenvalues hTsym]
  refine Finset.prod_nonneg fun k _ => ?_
  let v := hTsym.eigenvectorBasis rfl k
  have hv_norm : ‖v‖ = 1 := (hTsym.eigenvectorBasis rfl).orthonormal.1 k
  have h1 := hTnn v
  rw [hTsym.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at h1
  exact h1

lemma IsPosDef.id : IsPosDef (LinearMap.id : V →ₗ[ℝ] V) := by
  refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
  rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

lemma IsPosDef.smul {A : V →ₗ[ℝ] V} (hA : IsPosDef A) {t : ℝ} (ht : 0 < t) :
    IsPosDef (t • A) := by
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hA.1 x y]
  · rw [LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_pos ht (hA.2 x hx)

lemma IsPosDef.add {A B : V →ₗ[ℝ] V} (hA : IsPosDef A) (hB : IsPosDef B) :
    IsPosDef (A + B) := by
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [LinearMap.add_apply, inner_add_left]
  exact add_pos (hA.2 x hx) (hB.2 x hx)

lemma IsPosDef.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {A : ι → V →ₗ[ℝ] V} (hA : ∀ i ∈ s, IsPosDef (A i)) :
    IsPosDef (∑ i ∈ s, A i) := by
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i hi => (hA i hi).1 x y
  · simp only [LinearMap.sum_apply, sum_inner]
    exact Finset.sum_pos (fun i hi => (hA i hi).2 x hx) hs

lemma IsPosDef.eigenvalues_pos [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A)
    (k : Fin (Module.finrank ℝ V)) :
    0 < hA.1.eigenvalues rfl k := by
  let v := hA.1.eigenvectorBasis rfl k
  have hv_norm : ‖v‖ = 1 := (hA.1.eigenvectorBasis rfl).orthonormal.1 k
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hpos : 0 < ⟪A v, v⟫ := hA.2 v hv_ne
  have heig : A v = hA.1.eigenvalues rfl k • v := hA.1.apply_eigenvectorBasis rfl k
  rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm, one_pow,
    mul_one] at hpos
  exact hpos

lemma IsPosDef.det_pos [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A) :
    0 < LinearMap.det A := by
  rw [isSymmetric_det_eq_prod_eigenvalues hA.1]
  exact Finset.prod_pos fun k _ => hA.eigenvalues_pos k

lemma IsPosDef.det_ne_zero [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A) :
    LinearMap.det A ≠ 0 := hA.det_pos.ne'

lemma IsPosDef.of_isSymmetric_nonneg_det_pos [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hAsym : A.IsSymmetric) (hAnn : ∀ x : V, 0 ≤ ⟪A x, x⟫) (hdet : 0 < LinearMap.det A) :
    IsPosDef A := by
  have heig_nn : ∀ k : Fin (Module.finrank ℝ V), 0 ≤ hAsym.eigenvalues rfl k := fun k => by
    let v := hAsym.eigenvectorBasis rfl k
    have hv_norm : ‖v‖ = 1 := (hAsym.eigenvectorBasis rfl).orthonormal.1 k
    have hnn := hAnn v
    rw [hAsym.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at hnn
    exact hnn
  have heig_pos : ∀ k : Fin (Module.finrank ℝ V), 0 < hAsym.eigenvalues rfl k := fun k => by
    rcases (heig_nn k).eq_or_lt with h0 | hpos
    · exfalso
      rw [isSymmetric_det_eq_prod_eigenvalues hAsym] at hdet
      have hprod0 : ∏ j : Fin (Module.finrank ℝ V), hAsym.eigenvalues rfl j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0.symm
      linarith
    · exact hpos
  refine ⟨hAsym, fun x hx => ?_⟩
  let b := hAsym.eigenvectorBasis rfl
  have hexpand : ⟪A x, x⟫ = ∑ k, hAsym.eigenvalues rfl k * ⟪x, b k⟫ ^ 2 := by
    have hAx : A x = ∑ k, (hAsym.eigenvalues rfl k * ⟪x, b k⟫) • b k := by
      have hx_repr : x = ∑ k, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
      conv_lhs => rw [hx_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [b]
      rw [map_smul, hAsym.apply_eigenvectorBasis rfl k, smul_smul, real_inner_comm, mul_comm]
      rfl
    rw [hAx, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b k) x]
    ring
  rw [hexpand]
  have hnorm_sum : ∑ k, ⟪x, b k⟫ ^ 2 = ‖x‖ ^ 2 := by
    simpa [real_inner_comm] using b.sum_sq_inner_right x
  have hex : ∃ k, 0 < ⟪x, b k⟫ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k, ⟪x, b k⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (sq_nonneg _)
    rw [hnorm_sum] at h0
    exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  obtain ⟨k₀, hk₀⟩ := hex
  have hle : hAsym.eigenvalues rfl k₀ * ⟪x, b k₀⟫ ^ 2 ≤
      ∑ k, hAsym.eigenvalues rfl k * ⟪x, b k⟫ ^ 2 :=
    Finset.single_le_sum (f := fun k => hAsym.eigenvalues rfl k * ⟪x, b k⟫ ^ 2)
      (fun k _ => mul_nonneg (heig_pos k).le (sq_nonneg _)) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le (mul_pos (heig_pos k₀) hk₀) hle

lemma IsPosDef.conj_adjoint [FiniteDimensional ℝ V] {A T : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (hT : LinearMap.det T ≠ 0) :
    IsPosDef (LinearMap.adjoint T ∘ₗ A ∘ₗ T) := by
  have hT_inj : Function.Injective T := (LinearMap.equivOfDetNeZero T hT).injective
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    exact hA.1 (T x) (T y)
  · simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact hA.2 (T x) (fun h0 => hx (hT_inj (by rwa [map_zero])))

/-- Real spectral power `A ^ r` of a positive-definite operator `A : V →ₗ[ℝ] V`. -/
noncomputable def posDefPow [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (r : ℝ) : V →ₗ[ℝ] V :=
  ∑ k : Fin (Module.finrank ℝ V),
    ((hA.1.eigenvalues rfl k) ^ r) • rankOne (hA.1.eigenvectorBasis rfl k)
      (hA.1.eigenvectorBasis rfl k)

private lemma posDefPow_apply_eigenvector [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (r : ℝ) (k : Fin (Module.finrank ℝ V)) :
    posDefPow hA r (hA.1.eigenvectorBasis rfl k) =
      ((hA.1.eigenvalues rfl k) ^ r) • hA.1.eigenvectorBasis rfl k := by
  simp only [posDefPow, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
  rw [Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, (hA.1.eigenvectorBasis rfl).orthonormal.1 k, one_pow, one_smul]
  · intro j _ hjk
    have horth : ⟪hA.1.eigenvectorBasis rfl k, hA.1.eigenvectorBasis rfl j⟫ = 0 :=
      (hA.1.eigenvectorBasis rfl).orthonormal.2 (Ne.symm hjk)
    rw [horth, zero_smul, smul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma posDefPow_isPosDef [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (r : ℝ) : IsPosDef (posDefPow hA r) := by
  refine ⟨sum_rankOne_isSymmetric _ _ _, fun x hx => ?_⟩
  simp only [posDefPow, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real, inner_rankOne_self]
  have hnorm_sum : ∑ k, ⟪x, hA.1.eigenvectorBasis rfl k⟫ ^ 2 = ‖x‖ ^ 2 := by
    simpa [real_inner_comm] using (hA.1.eigenvectorBasis rfl).sum_sq_inner_right x
  have hex : ∃ k, 0 < ⟪x, hA.1.eigenvectorBasis rfl k⟫ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k, ⟪x, hA.1.eigenvectorBasis rfl k⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (sq_nonneg _)
    rw [hnorm_sum] at h0
    exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  obtain ⟨k₀, hk₀⟩ := hex
  have hle : hA.1.eigenvalues rfl k₀ ^ r * ⟪x, hA.1.eigenvectorBasis rfl k₀⟫ ^ 2 ≤
      ∑ k, hA.1.eigenvalues rfl k ^ r * ⟪x, hA.1.eigenvectorBasis rfl k⟫ ^ 2 :=
    Finset.single_le_sum
      (f := fun k => hA.1.eigenvalues rfl k ^ r * ⟪x, hA.1.eigenvectorBasis rfl k⟫ ^ 2)
      (fun k _ => mul_nonneg (Real.rpow_pos_of_pos (hA.eigenvalues_pos k) r).le (sq_nonneg _))
      (Finset.mem_univ k₀)
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (hA.eigenvalues_pos k₀) r) hk₀) hle

lemma posDefPow_comp [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (r s : ℝ) :
    posDefPow hA r ∘ₗ posDefPow hA s = posDefPow hA (r + s) := by
  refine (hA.1.eigenvectorBasis rfl).toBasis.ext fun k => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, posDefPow_apply_eigenvector,
    map_smul, smul_smul]
  rw [mul_comm, ← Real.rpow_add (hA.eigenvalues_pos k), add_comm]

lemma posDefPow_zero [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A) :
    posDefPow hA 0 = LinearMap.id := by
  refine (hA.1.eigenvectorBasis rfl).toBasis.ext fun k => ?_
  simp [posDefPow_apply_eigenvector]

lemma posDefPow_one [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A) :
    posDefPow hA 1 = A := by
  refine (hA.1.eigenvectorBasis rfl).toBasis.ext fun k => ?_
  simp [posDefPow_apply_eigenvector, hA.1.apply_eigenvectorBasis rfl k]

lemma det_posDefPow [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsPosDef A) (r : ℝ) :
    LinearMap.det (posDefPow hA r) = (LinearMap.det A) ^ r := by
  let b := hA.1.eigenvectorBasis rfl
  rw [← LinearMap.det_toMatrix b.toBasis, isSymmetric_det_eq_prod_eigenvalues hA.1]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (posDefPow hA r) =
      Matrix.diagonal (fun k => (hA.1.eigenvalues rfl k) ^ r) := by
    ext j k
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    dsimp only [b]
    rw [posDefPow_apply_eigenvector, map_smul, Finsupp.smul_apply, smul_eq_mul,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self]
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hjk]
  rw [hmat, Matrix.det_diagonal, finset_prod_rpow (fun k _ => (hA.eigenvalues_pos k).le)]

/-- **Hadamard's inequality** for positive-definite endomorphisms: the determinant of `P` is at
most the product of its diagonal entries `⟪P (b k), b k⟫` in any orthonormal basis `b`. -/
lemma IsPosDef.det_le_prod_inner [FiniteDimensional ℝ V] {P : V →ₗ[ℝ] V}
    (hP : IsPosDef P) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V) :
    LinearMap.det P ≤ ∏ k : κ, ⟪P (b k), b k⟫ := by
  classical
  by_cases hempty : IsEmpty κ
  · have hdim : Module.finrank ℝ V = 0 := by
      rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_eq_zero]
    rw [isSymmetric_det_eq_prod_eigenvalues hP.1]
    have h1 : ∏ k : Fin (Module.finrank ℝ V), hP.1.eigenvalues rfl k = 1 := by
      have : IsEmpty (Fin (Module.finrank ℝ V)) := by rw [hdim]; infer_instance
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1, Finset.univ_eq_empty, Finset.prod_empty]
  · have : Nonempty κ := not_isEmpty_iff.mp hempty
    have hm_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hd_pos : ∀ k : κ, 0 < ⟪P (b k), b k⟫ := fun k => by
      have hb_ne : b k ≠ 0 := by
        intro h0; have := b.orthonormal.1 k; rw [h0, norm_zero] at this; norm_num at this
      exact hP.2 (b k) hb_ne
    let d : κ → ℝ := fun k => ⟪P (b k), b k⟫
    let S : V →ₗ[ℝ] V := ∑ k : κ, (d k ^ (-(1 / 2 : ℝ))) • rankOne (b k) (b k)
    have hS_apply : ∀ k : κ, S (b k) = (d k ^ (-(1 / 2 : ℝ))) • b k := fun k => by
      simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
      rw [Finset.sum_eq_single k]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, one_smul]
      · intro j _ hjk
        have horth : ⟪b k, b j⟫ = 0 := b.orthonormal.2 (Ne.symm hjk)
        rw [horth, zero_smul, smul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hS_symm : S.IsSymmetric := sum_rankOne_isSymmetric _ _ _
    have hS_det : LinearMap.det S = ∏ k : κ, d k ^ (-(1 / 2 : ℝ)) := by
      rw [← LinearMap.det_toMatrix b.toBasis]
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis S =
          Matrix.diagonal (fun k => d k ^ (-(1 / 2 : ℝ))) := by
        ext j k
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hS_apply,
          map_smul, Finsupp.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_self]
        by_cases hjk : j = k
        · subst hjk; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hjk]
      rw [hmat, Matrix.det_diagonal]
    have hS_det_ne : LinearMap.det S ≠ 0 := by
      rw [hS_det]; exact (Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hd_pos k) _).ne'
    let Q : V →ₗ[ℝ] V := S ∘ₗ P ∘ₗ S
    have hQ_posDef : IsPosDef Q := by
      have h := hP.conj_adjoint hS_det_ne
      rwa [hS_symm.adjoint_eq] at h
    have hQ_tr : LinearMap.trace ℝ V Q = (Fintype.card κ : ℝ) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      have hdiag : ∀ k : κ,
          Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis Q) k = 1 := fun k => by
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
          real_inner_comm]
        simp only [Q, LinearMap.comp_apply]
        rw [hS_symm, hS_apply, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hsq : d k ^ (-(1 / 2 : ℝ)) * (d k ^ (-(1 / 2 : ℝ)) * d k) = 1 := by
          rw [← mul_assoc, ← Real.rpow_add (hd_pos k)]
          have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by ring
          rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ (hd_pos k).ne']
        simpa [d, mul_comm, mul_left_comm, mul_assoc] using hsq
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hdim_eq : Module.finrank ℝ V = Fintype.card κ :=
      Module.finrank_eq_card_basis b.toBasis
    have hQ_det_le : LinearMap.det Q ≤ 1 := by
      rw [isSymmetric_det_eq_prod_eigenvalues hQ_posDef.1]
      have hn_pos : (0 : ℝ) < (Module.finrank ℝ V : ℝ) := by rw [hdim_eq]; exact hm_pos
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin (Module.finrank ℝ V) => (Module.finrank ℝ V : ℝ)⁻¹)
        (fun k : Fin (Module.finrank ℝ V) => hQ_posDef.1.eigenvalues rfl k)
        (fun _ _ => inv_nonneg.mpr hn_pos.le)
        (by simp [hn_pos.ne'])
        (fun k _ => (hQ_posDef.eigenvalues_pos k).le)
      have hsum_eq : ∑ k : Fin (Module.finrank ℝ V),
          (Module.finrank ℝ V : ℝ)⁻¹ * hQ_posDef.1.eigenvalues rfl k = 1 := by
        rw [← Finset.mul_sum, ← isSymmetric_trace_eq_sum_eigenvalues hQ_posDef.1, hQ_tr, ← hdim_eq,
          inv_mul_cancel₀ hn_pos.ne']
      rw [hsum_eq] at hamgm
      have hprod_eq : (∏ k : Fin (Module.finrank ℝ V),
            hQ_posDef.1.eigenvalues rfl k ^ (Module.finrank ℝ V : ℝ)⁻¹) ^ Module.finrank ℝ V =
          ∏ k : Fin (Module.finrank ℝ V), hQ_posDef.1.eigenvalues rfl k := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_posDef.eigenvalues_pos k).le,
          inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
      have hpow := pow_le_pow_left₀
        (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hQ_posDef.eigenvalues_pos k).le _)
        hamgm (Module.finrank ℝ V)
      rw [hprod_eq, one_pow] at hpow
      exact hpow
    have hQ_det : LinearMap.det Q = (∏ k : κ, d k)⁻¹ * LinearMap.det P := by
      simp only [Q, LinearMap.det_comp, hS_det]
      have hprod_sq : (∏ k : κ, d k ^ (-(1 / 2 : ℝ))) * (∏ k : κ, d k ^ (-(1 / 2 : ℝ))) =
          (∏ k : κ, d k)⁻¹ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Real.rpow_add (hd_pos k)]
        have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by ring
        rw [h1, Real.rpow_neg_one]
      calc
        (∏ k : κ, d k ^ (-(1 / 2 : ℝ))) * (LinearMap.det P * ∏ k : κ, d k ^ (-(1 / 2 : ℝ)))
            = ((∏ k : κ, d k ^ (-(1 / 2 : ℝ))) * (∏ k : κ, d k ^ (-(1 / 2 : ℝ)))) *
                LinearMap.det P := by ring
        _ = (∏ k : κ, d k)⁻¹ * LinearMap.det P := by rw [hprod_sq]
    have hprod_pos : 0 < ∏ k : κ, d k := Finset.prod_pos fun k _ => hd_pos k
    rw [hQ_det] at hQ_det_le
    calc
      LinearMap.det P = (∏ k : κ, d k) * ((∏ k : κ, d k)⁻¹ * LinearMap.det P) := by
        rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
      _ ≤ (∏ k : κ, d k) * 1 := mul_le_mul_of_nonneg_left hQ_det_le hprod_pos.le
      _ = ∏ k : κ, d k := mul_one _

/-- Change of variables in `lintegral` under an invertible linear endomorphism. -/
lemma lintegral_comp_linearMap_of_det_ne_zero [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {T : V →ₗ[ℝ] V} (hT : LinearMap.det T ≠ 0) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : V, f (T x) = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ y : V, f y := by
  have hT_meas : Measurable T := T.continuous_of_finiteDimensional.measurable
  rw [← lintegral_map hf hT_meas, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT,
    lintegral_smul_measure, smul_eq_mul]

/-- Exact centered Gaussian `lintegral` for a positive-definite quadratic form. -/
private lemma lintegral_exp_neg_inner_posDef [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {A : V →ₗ[ℝ] V} (hA : IsPosDef A) :
    ∫⁻ y : V, ENNReal.ofReal (Real.exp (-⟪A y, y⟫ / 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        (LinearMap.det A) ^ (-(1 / 2 : ℝ))) := by
  let S := posDefPow hA (1 / 2)
  have hS_posDef : IsPosDef S := posDefPow_isPosDef hA (1 / 2)
  have hS_sq : S ∘ₗ S = A := by
    dsimp only [S]
    rw [posDefPow_comp]
    have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by ring
    rw [h1, posDefPow_one]
  have hS_det : LinearMap.det S = (LinearMap.det A) ^ (1 / 2 : ℝ) := det_posDefPow hA (1 / 2)
  have hinner : ∀ y : V, ⟪A y, y⟫ = ‖S y‖ ^ 2 := fun y => by
    rw [← hS_sq, LinearMap.comp_apply, hS_posDef.1, real_inner_self_eq_norm_sq]
  simp_rw [hinner]
  have hmeas : Measurable (fun z : V => ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2))) :=
    (by fun_prop : Continuous fun z : V => Real.exp (-(‖z‖ ^ 2) / 2)).measurable.ennreal_ofReal
  rw [lintegral_comp_linearMap_of_det_ne_zero hS_posDef.det_ne_zero hmeas]
  have hgauss : ∫⁻ z : V, ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2)) := by
    have h1 : (fun z : V => ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2))) =
        fun z : V => ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2)) *
          ENNReal.ofReal (stdGaussianDensity z) := by
      ext z
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold stdGaussianDensity
      rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h0 : (Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    rw [h1, lintegral_const_mul _ (continuous_stdGaussianDensity.measurable.ennreal_ofReal),
      lintegral_stdGaussianDensity_eq_one, mul_one]
  rw [hgauss, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [hS_det, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hA.det_pos _)),
    ← Real.rpow_neg hA.det_pos.le, mul_comm]

/-- If `M : V →ₗ[ℝ] V` is symmetric PSD and has a nontrivial kernel, then
`∫⁻ x, exp (-⟪M x, x⟫ / 2) = ⊤`. -/
private lemma lintegral_exp_neg_inner_eq_top_of_ker_ne_bot [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {M : V →ₗ[ℝ] V} (hMsym : M.IsSymmetric)
    {v : V} (hv_ne : v ≠ 0) (hv_ker : M v = 0) :
    ∫⁻ x : V, ENNReal.ofReal (Real.exp (-⟪M x, x⟫ / 2)) = ⊤ := by
  let u : V := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hMu : M u = 0 := by simp [u, hv_ker]
  let ψ := orthoSplitProd hu_norm
  have hmp : MeasurePreserving ψ volume volume := measurePreserving_orthoSplitProd hu_norm
  have hψ_cont : Continuous (fun p : ℝ × orthoHyperplane u => ψ.symm p) :=
    (ψ.symm : ℝ × orthoHyperplane u →ₗ[ℝ] V).continuous_of_finiteDimensional
  have hquad_cont : Continuous (fun p : ℝ × orthoHyperplane u =>
      Real.exp (-⟪M (ψ.symm p), ψ.symm p⟫ / 2)) :=
    Real.continuous_exp.comp (((M.continuous_of_finiteDimensional.comp hψ_cont).inner
      hψ_cont).neg.div_const 2)
  have hmeas_g : Measurable (fun p : ℝ × orthoHyperplane u =>
      ENNReal.ofReal (Real.exp (-⟪M (ψ.symm p), ψ.symm p⟫ / 2))) :=
    hquad_cont.measurable.ennreal_ofReal
  have hcomp : ∫⁻ x : V, ENNReal.ofReal (Real.exp (-⟪M x, x⟫ / 2)) =
      ∫⁻ p : ℝ × orthoHyperplane u,
        ENNReal.ofReal (Real.exp (-⟪M (ψ.symm p), ψ.symm p⟫ / 2)) := by
    have h1 := hmp.lintegral_comp hmeas_g
    simpa [LinearEquiv.symm_apply_apply] using h1
  rw [hcomp, Measure.volume_eq_prod, lintegral_prod _ hmeas_g.aemeasurable]
  have hindep : ∀ (s : ℝ) (w : orthoHyperplane u),
      ⟪M (ψ.symm (s, w)), ψ.symm (s, w)⟫ = ⟪M (w : V), (w : V)⟫ := fun s w => by
    rw [orthoSplitProd_symm_apply, map_add, map_smul, hMu, smul_zero, zero_add,
      inner_add_right, hMsym (w : V) (s • u), map_smul, hMu, smul_zero, inner_zero_right, zero_add]
  simp_rw [hindep, lintegral_const]
  have hpos_slice : 0 < ∫⁻ w : orthoHyperplane u,
      ENNReal.ofReal (Real.exp (-⟪M (w : V), (w : V)⟫ / 2)) := by
    have hcont : Continuous (fun w : orthoHyperplane u =>
        ENNReal.ofReal (Real.exp (-⟪M (w : V), (w : V)⟫ / 2))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (((M.continuous_of_finiteDimensional.comp
          continuous_subtype_val).inner continuous_subtype_val).neg.div_const 2))
    exact (lintegral_pos_iff_support hcont.measurable).mpr
      (hcont.isOpen_support.measure_pos volume ⟨0, by simp⟩)
  have hvol_real : (volume : Measure ℝ) Set.univ = ⊤ := by simp
  rw [hvol_real, ENNReal.mul_top hpos_slice.ne']

lemma coe_orthogonalProjectionOnto_add_orthogonal [FiniteDimensional ℝ V]
    (U : Submodule ℝ V) (x : V) :
    (U.orthogonalProjectionOnto x : V) + (Uᗮ.orthogonalProjectionOnto x : V) = x :=
  Submodule.starProjection_add_starProjection_orthogonal x

/-- Orthogonal splitting linear isometry `V ≃ₗᵢ[ℝ] WithLp 2 (U × Uᗮ)` for a submodule `U ≤ V`. -/
private noncomputable def subspaceSplitL2 [FiniteDimensional ℝ V] (U : Submodule ℝ V) :
    V ≃ₗᵢ[ℝ] WithLp 2 (U × Uᗮ) where
  toFun x := WithLp.toLp 2 (U.orthogonalProjectionOnto x, Uᗮ.orthogonalProjectionOnto x)
  invFun p := ((WithLp.ofLp p).1 : V) + ((WithLp.ofLp p).2 : V)
  left_inv x := coe_orthogonalProjectionOnto_add_orthogonal U x
  right_inv p := by
    apply WithLp.ofLp_injective 2
    rcases p with ⟨⟨u, w⟩⟩
    have hu_orth : Uᗮ.orthogonalProjectionOnto (u : V) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact u.2
    have hw_orth : U.orthogonalProjectionOnto (w : V) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact w.2
    ext
    · change (U.orthogonalProjectionOnto ((u : V) + (w : V)) : V) = (u : V)
      rw [map_add, hw_orth, add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
    · change (Uᗮ.orthogonalProjectionOnto ((u : V) + (w : V)) : V) = (w : V)
      rw [map_add, hu_orth, zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (U.orthogonalProjectionOnto x, Uᗮ.orthogonalProjectionOnto x)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(U.orthogonalProjectionOnto x : V)‖ ^ 2 +
          ‖(Uᗮ.orthogonalProjectionOnto x : V)‖ ^ 2 = ‖x‖ ^ 2
      have horth : ⟪(U.orthogonalProjectionOnto x : V), (Uᗮ.orthogonalProjectionOnto x : V)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (U.orthogonalProjectionOnto x).2
          (Uᗮ.orthogonalProjectionOnto x).2
      have hadd := coe_orthogonalProjectionOnto_add_orthogonal U x
      conv_rhs => rw [← hadd]
      rw [norm_add_sq_real, horth]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal splitting linear equivalence `V ≃ₗ[ℝ] U × Uᗮ` for a submodule `U ≤ V`. -/
private noncomputable def subspaceSplitProd [FiniteDimensional ℝ V] (U : Submodule ℝ V) :
    V ≃ₗ[ℝ] U × Uᗮ :=
  (subspaceSplitL2 U).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (U × Uᗮ))

private lemma subspaceSplitProd_apply [FiniteDimensional ℝ V] (U : Submodule ℝ V) (x : V) :
    subspaceSplitProd U x = (U.orthogonalProjectionOnto x, Uᗮ.orthogonalProjectionOnto x) := rfl

private lemma subspaceSplitProd_symm_apply [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    (p : U × Uᗮ) :
    (subspaceSplitProd U).symm p = (p.1 : V) + (p.2 : V) := rfl

private lemma measurePreserving_subspaceSplitProd [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (U : Submodule ℝ V) :
    MeasurePreserving (subspaceSplitProd U) (volume : Measure V)
      (volume : Measure (U × Uᗮ)) :=
  (WithLp.volume_preserving_ofLp (U := U) (V := Uᗮ)).comp (subspaceSplitL2 U).measurePreserving

/-- Block-diagonal operator on `V = U ⊕ Uᗮ` acting as `A₁` on `U` and `A₂` on `Uᗮ`. -/
private noncomputable def blockDiag [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    (A₁ : U →ₗ[ℝ] U) (A₂ : Uᗮ →ₗ[ℝ] Uᗮ) : V →ₗ[ℝ] V :=
  (subspaceSplitProd U).symm.toLinearMap ∘ₗ LinearMap.prodMap A₁ A₂ ∘ₗ
    (subspaceSplitProd U).toLinearMap

private lemma blockDiag_apply [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    (A₁ : U →ₗ[ℝ] U) (A₂ : Uᗮ →ₗ[ℝ] Uᗮ) (x : V) :
    blockDiag U A₁ A₂ x =
      (A₁ (U.orthogonalProjectionOnto x) : V) + (A₂ (Uᗮ.orthogonalProjectionOnto x) : V) := rfl

private lemma inner_blockDiag [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    (A₁ : U →ₗ[ℝ] U) (A₂ : Uᗮ →ₗ[ℝ] Uᗮ) (x y : V) :
    ⟪blockDiag U A₁ A₂ x, y⟫ =
      ⟪A₁ (U.orthogonalProjectionOnto x), U.orthogonalProjectionOnto y⟫ +
        ⟪A₂ (Uᗮ.orthogonalProjectionOnto x), Uᗮ.orthogonalProjectionOnto y⟫ := by
  have hy := (coe_orthogonalProjectionOnto_add_orthogonal U y).symm
  conv_lhs => rw [hy, blockDiag_apply]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h12 :
      ⟪(A₁ (U.orthogonalProjectionOnto x) : V), (Uᗮ.orthogonalProjectionOnto y : V)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (A₁ (U.orthogonalProjectionOnto x)).2
      (Uᗮ.orthogonalProjectionOnto y).2
  have h21 :
      ⟪(A₂ (Uᗮ.orthogonalProjectionOnto x) : V), (U.orthogonalProjectionOnto y : V)⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (U.orthogonalProjectionOnto y).2
      (A₂ (Uᗮ.orthogonalProjectionOnto x)).2
  rw [h12, h21, add_zero, zero_add]; rfl

private lemma blockDiag_isPosDef [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    {A₁ : U →ₗ[ℝ] U} {A₂ : Uᗮ →ₗ[ℝ] Uᗮ} (h₁ : IsPosDef A₁) (h₂ : IsPosDef A₂) :
    IsPosDef (blockDiag U A₁ A₂) := by
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · rw [inner_blockDiag, h₁.1, h₂.1]
    conv_rhs => rw [real_inner_comm, inner_blockDiag]
    rw [real_inner_comm (A₁ _), real_inner_comm (A₂ _)]
  · rw [inner_blockDiag]
    by_cases h1 : U.orthogonalProjectionOnto x = 0
    · have h2 : Uᗮ.orthogonalProjectionOnto x ≠ 0 := by
        intro h2
        apply hx
        have hadd := coe_orthogonalProjectionOnto_add_orthogonal U x
        rw [h1, h2] at hadd; simpa using hadd.symm
      rw [h1, map_zero, inner_zero_left, zero_add]
      exact h₂.2 _ h2
    · exact add_pos_of_pos_of_nonneg (h₁.2 _ h1) (h₂.inner_nonneg _)

private lemma det_blockDiag [FiniteDimensional ℝ V] (U : Submodule ℝ V)
    (A₁ : U →ₗ[ℝ] U) (A₂ : Uᗮ →ₗ[ℝ] Uᗮ) :
    LinearMap.det (blockDiag U A₁ A₂) = LinearMap.det A₁ * LinearMap.det A₂ := by
  have hconj : LinearMap.det (blockDiag U A₁ A₂) =
      LinearMap.det (LinearMap.prodMap A₁ A₂) :=
    LinearMap.det_conj (LinearMap.prodMap A₁ A₂) (subspaceSplitProd U).symm
  rw [hconj]
  let b₁ := Module.finBasis ℝ U
  let b₂ := Module.finBasis ℝ Uᗮ
  let b := b₁.prod b₂
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂]
  have hmat : LinearMap.toMatrix b b (LinearMap.prodMap A₁ A₂) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ A₁) 0 0 (LinearMap.toMatrix b₂ b₂ A₂) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks]
      | inr j =>
        simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks]
    | inr i =>
      cases j with
      | inl j =>
        simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks]
      | inr j =>
        simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]

/-- Preimage of a null set under a surjective linear map between finite-dimensional real inner
product spaces has Lebesgue measure zero. -/
lemma measure_preimage_null_of_surjective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {B : E →ₗ[ℝ] F} (hB : Function.Surjective B) {N : Set F} (hN : volume N = 0) :
    volume (B ⁻¹' N) = 0 := by
  let K := LinearMap.ker B
  let ψ := subspaceSplitProd K
  have hmp : MeasurePreserving ψ volume volume := measurePreserving_subspaceSplitProd K
  -- Restrict `B` to `Kᗮ`: this is a linear equivalence `Kᗮ ≃ₗ[ℝ] F`.
  let B_orth : Kᗮ →ₗ[ℝ] F := B.comp Kᗮ.subtype
  have hB_inj : Function.Injective B_orth := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxK : (x : E) ∈ K := hx
    have h0 : ⟪(x : E), (x : E)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hxK x.2
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  have hB_surj : Function.Surjective B_orth := fun y => by
    obtain ⟨x, rfl⟩ := hB y
    refine ⟨Kᗮ.orthogonalProjectionOnto x, ?_⟩
    have hadd := coe_orthogonalProjectionOnto_add_orthogonal K x
    have hK0 : B (K.orthogonalProjectionOnto x : E) = 0 := (K.orthogonalProjectionOnto x).2
    calc
      B_orth (Kᗮ.orthogonalProjectionOnto x) = B (Kᗮ.orthogonalProjectionOnto x : E) := rfl
      _ = B (K.orthogonalProjectionOnto x : E) + B (Kᗮ.orthogonalProjectionOnto x : E) := by
            rw [hK0, zero_add]
      _ = B ((K.orthogonalProjectionOnto x : E) + (Kᗮ.orthogonalProjectionOnto x : E)) :=
            (map_add _ _ _).symm
      _ = B x := by rw [hadd]
  let e : Kᗮ ≃ₗ[ℝ] F := LinearEquiv.ofBijective B_orth ⟨hB_inj, hB_surj⟩
  have hpre : B ⁻¹' N = ψ ⁻¹' (Set.univ ×ˢ (e ⁻¹' N)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    have hadd := coe_orthogonalProjectionOnto_add_orthogonal K x
    have hK0 : B (K.orthogonalProjectionOnto x : E) = 0 := (K.orthogonalProjectionOnto x).2
    have hBx : B x = e (ψ x).2 := by
      conv_lhs => rw [← hadd]
      rw [map_add, hK0, zero_add]; rfl
    rw [hBx]
  have heN : volume (e ⁻¹' N) = 0 := by
    have hmeas_e : Measure.IsAddHaarMeasure (Measure.map e.symm (volume : Measure F)) :=
      (e.symm : F ≃+ Kᗮ).isAddHaarMeasure_map volume
        (e.symm : F →ₗ[ℝ] Kᗮ).continuous_of_finiteDimensional
        (e : Kᗮ →ₗ[ℝ] F).continuous_of_finiteDimensional
    have habs : (volume : Measure Kᗮ) ≪ Measure.map e.symm (volume : Measure F) := by
      rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure Kᗮ)
        (Measure.map e.symm (volume : Measure F))]
      exact Measure.smul_absolutelyContinuous
    refine habs ?_
    let hme := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hmap_apply : Measure.map e.symm (volume : Measure F) (e ⁻¹' N) =
        volume (e.symm ⁻¹' (e ⁻¹' N)) := by
      change Measure.map hme (volume : Measure F) (e ⁻¹' N) = volume (hme ⁻¹' (e ⁻¹' N))
      exact hme.map_apply (e ⁻¹' N)
    rw [hmap_apply]
    have hEq : e.symm ⁻¹' (e ⁻¹' N) = N := by
      ext y; simp [LinearEquiv.apply_symm_apply]
    rw [hEq, hN]
  have hprod_null : (volume : Measure (K × Kᗮ)) (Set.univ ×ˢ (e ⁻¹' N)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, heN, mul_zero]
  rw [hpre, hmp.measure_preimage (NullMeasurableSet.of_null hprod_null), hprod_null]

end PosDef

/-! ### 2. Gaussian Brascamp–Lieb Constant, Gaussian Optimality, and Necessary Conditions -/

section GaussianConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]

/-- The Brascamp–Lieb quadratic-form operator `∑ i, c i • (B_i^* A_i B_i)` on `E`. -/
@[expose]
noncomputable def brascampLiebDatumOp (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ)
    (A : ∀ i, F i →ₗ[ℝ] F i) : E →ₗ[ℝ] E :=
  ∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ A i ∘ₗ B i)

lemma brascampLiebDatumOp_isSymmetric (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ)
    {A : ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ i, (A i).IsSymmetric) :
    (brascampLiebDatumOp B c A).IsSymmetric := by
  intro x y
  simp only [brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, hA i (B i x) (B i y)]

lemma inner_brascampLiebDatumOp (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ)
    (A : ∀ i, F i →ₗ[ℝ] F i) (x y : E) :
    ⟪brascampLiebDatumOp B c A x, y⟫ = ∑ i, c i * ⟪A i (B i x), B i y⟫ := by
  simp only [brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    sum_inner, inner_smul_left, RCLike.conj_to_real, LinearMap.adjoint_inner_left]

lemma inner_brascampLiebDatumOp_nonneg (B : ∀ i, E →ₗ[ℝ] F i) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {A : ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ i, IsPosDef (A i)) (x : E) :
    0 ≤ ⟪brascampLiebDatumOp B c A x, x⟫ := by
  rw [inner_brascampLiebDatumOp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) ((hA i).inner_nonneg _)

/-- The **Gaussian Brascamp–Lieb constant** `BL_g(B, c) : ℝ≥0∞`:
$$\mathrm{BL}_g(\mathbf{B}, \mathbf{c})
  = \sup_{A_i > 0}
    \left(\frac{\prod_i (\det A_i)^{c_i}}
      {\det\!\left(\sum_i c_i B_i^* A_i B_i\right)}\right)^{1/2}.$$ -/
@[expose]
noncomputable def brascampLiebGaussianConst (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (A : ∀ i, F i →ₗ[ℝ] F i) (_ : ∀ i, IsPosDef (A i)),
    ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) /
      ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c A))) ^ (1 / 2 : ℝ)

lemma le_brascampLiebGaussianConst (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ)
    (A : ∀ i, F i →ₗ[ℝ] F i) (hA : ∀ i, IsPosDef (A i)) :
    ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) /
      ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c A))) ^ (1 / 2 : ℝ) ≤
      brascampLiebGaussianConst B c :=
  le_iSup₂ (f := fun (A : ∀ i, F i →ₗ[ℝ] F i) (_ : ∀ i, IsPosDef (A i)) =>
    ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) /
      ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c A))) ^ (1 / 2 : ℝ)) A hA

/-- **Gaussian exhaustion optimality (Lieb 1990):** any constant `C : ℝ≥0∞` for which the
Brascamp–Lieb inequality holds on all measurable functions must satisfy
`brascampLiebGaussianConst B c ≤ C`. -/
theorem brascampLiebGaussianConst_le [MeasurableSpace E] [BorelSpace E]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) {C : ℝ≥0∞}
    (hC : ∀ (f : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ C * ∏ i, (∫⁻ y : F i, f i y) ^ c i) :
    brascampLiebGaussianConst B c ≤ C := by
  -- Helper: evaluate `hC` on centered Gaussians `y ↦ exp (-⟪A i y, y⟫ / 2)`.
  have hgauss_test : ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) →
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (-⟪brascampLiebDatumOp B c A x, x⟫ / 2)) ≤
        C * ENNReal.ofReal ((2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) *
          ∏ i, (LinearMap.det (A i)) ^ (-(c i / 2))) := fun A hA => by
    let f : ∀ i, F i → ℝ≥0∞ := fun i y => ENNReal.ofReal (Real.exp (-⟪A i y, y⟫ / 2))
    have hf : ∀ i, Measurable (f i) := fun i =>
      (by fun_prop : Continuous fun y : F i => Real.exp (-⟪A i y, y⟫ / 2)).measurable.ennreal_ofReal
    have htest := hC f hf
    have hlhs : (fun x : E => ∏ i, f i (B i x) ^ c i) =
        fun x : E => ENNReal.ofReal (Real.exp (-⟪brascampLiebDatumOp B c A x, x⟫ / 2)) := by
      ext x
      have hterm : ∀ i, f i (B i x) ^ c i =
          ENNReal.ofReal (Real.exp (-(c i * ⟪A i (B i x), B i x⟫) / 2)) := fun i => by
        dsimp only [f]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
      congr 1
      rw [← Real.exp_sum, inner_brascampLiebDatumOp, ← Finset.sum_div, Finset.sum_neg_distrib]
    have hrhs : ∏ i, (∫⁻ y : F i, f i y) ^ c i =
        ENNReal.ofReal ((2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) *
          ∏ i, (LinearMap.det (A i)) ^ (-(c i / 2))) := by
      have hfac : ∀ i, (∫⁻ y : F i, f i y) ^ c i =
          ENNReal.ofReal ((2 * Real.pi) ^ (c i * (Module.finrank ℝ (F i) : ℝ) / 2) *
            (LinearMap.det (A i)) ^ (-(c i / 2))) := fun i => by
        dsimp only [f]
        rw [lintegral_exp_neg_inner_posDef (hA i),
          ENNReal.ofReal_rpow_of_pos (mul_pos (by positivity)
            (Real.rpow_pos_of_pos (hA i).det_pos _))]
        congr 1
        rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos (hA i).det_pos _).le,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          ← Real.rpow_mul (hA i).det_pos.le]
        congr 1 <;> congr 1 <;> ring
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (by positivity) (Real.rpow_pos_of_pos (hA i).det_pos _).le)]
      congr 1
      rw [Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← Finset.sum_div]
    rwa [hlhs, hrhs] at htest
  -- Case 1: `∑ i, c i * dim (F i) ≠ dim E` or `⋂ ker (B i) ≠ ⊥` forces `C = ⊤`.
  by_cases hker : ∃ v : E, v ≠ 0 ∧ ∀ i, B i v = 0
  · obtain ⟨v, hv_ne, hv_ker⟩ := hker
    have htest := hgauss_test (fun _ => LinearMap.id) (fun _ => IsPosDef.id)
    have hMv : brascampLiebDatumOp B c (fun _ => LinearMap.id) v = 0 := by
      simp [brascampLiebDatumOp, hv_ker]
    rw [lintegral_exp_neg_inner_eq_top_of_ker_ne_bot
      (brascampLiebDatumOp_isSymmetric B c fun _ _ _ => rfl) hv_ne hMv] at htest
    have hC_top : C = ⊤ := by
      by_contra hC_ne
      exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC_ne) ENNReal.ofReal_lt_top).ne
        (top_unique htest)
    rw [hC_top]; exact le_top
  push Not at hker
  have hM_posDef : ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) →
      IsPosDef (brascampLiebDatumOp B c A) := fun A hA => by
    refine ⟨brascampLiebDatumOp_isSymmetric B c (fun i => (hA i).1), fun x hx => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hker x hx
    rw [inner_brascampLiebDatumOp]
    have hle : c i₀ * ⟪A i₀ (B i₀ x), B i₀ x⟫ ≤ ∑ i, c i * ⟪A i (B i x), B i x⟫ :=
      Finset.single_le_sum (f := fun i => c i * ⟪A i (B i x), B i x⟫)
        (fun i _ => mul_nonneg (hc i).le ((hA i).inner_nonneg _)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (mul_pos (hc i₀) ((hA i₀).2 _ hi₀)) hle
  by_cases hscale : ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ)
  · -- Scaling holds: the `(2π)` powers cancel identically.
    refine iSup₂_le fun A hA => ?_
    have hM := hM_posDef A hA
    have htest := hgauss_test A hA
    rw [lintegral_exp_neg_inner_posDef hM, hscale] at htest
    have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by positivity
    have hdetA_pos : 0 < ∏ i, (LinearMap.det (A i)) ^ (-(c i / 2)) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA i).det_pos _
    have hdiv_le : ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (LinearMap.det (brascampLiebDatumOp B c A)) ^ (-(1 / 2 : ℝ))) /
        ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ∏ i, (LinearMap.det (A i)) ^ (-(c i / 2))) ≤ C :=
      ENNReal.div_le_of_le_mul htest
    have hlhs_eq :
        ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) /
          ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c A))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            (LinearMap.det (brascampLiebDatumOp B c A)) ^ (-(1 / 2 : ℝ))) /
          ENNReal.ofReal ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ∏ i, (LinearMap.det (A i)) ^ (-(c i / 2))) := by
      have hnum : ∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i =
          ENNReal.ofReal (∏ i, (LinearMap.det (A i)) ^ c i) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hA i).det_pos.le _)]
        exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hA i).det_pos
      rw [hnum, ← ENNReal.ofReal_div_of_pos hM.det_pos,
        ENNReal.ofReal_rpow_of_pos (div_pos
          (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA i).det_pos _) hM.det_pos),
        ← ENNReal.ofReal_div_of_pos (mul_pos hpi_pos hdetA_pos)]
      congr 1
      rw [Real.div_rpow (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hA i).det_pos _).le)
        hM.det_pos.le,
        finset_prod_rpow (fun i _ => (Real.rpow_pos_of_pos (hA i).det_pos _).le)]
      have hprod_inv : (∏ i, (LinearMap.det (A i)) ^ (-(c i / 2)))⁻¹ =
          ∏ i, ((LinearMap.det (A i)) ^ c i) ^ (1 / 2 : ℝ) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_neg (hA i).det_pos.le, neg_neg, ← Real.rpow_mul (hA i).det_pos.le]
        congr 1; ring
      have hdetM_inv : (LinearMap.det (brascampLiebDatumOp B c A)) ^ (-(1 / 2 : ℝ)) =
          ((LinearMap.det (brascampLiebDatumOp B c A)) ^ (1 / 2 : ℝ))⁻¹ :=
        Real.rpow_neg hM.det_pos.le (1 / 2 : ℝ)
      rw [mul_div_mul_left _ _ hpi_pos.ne', hdetM_inv,
        div_eq_mul_inv (∏ a, (LinearMap.det (A a) ^ c a) ^ (1 / 2 : ℝ)),
        div_eq_mul_inv (((LinearMap.det (brascampLiebDatumOp B c A)) ^ (1 / 2 : ℝ))⁻¹),
        hprod_inv, mul_comm]
    rwa [hlhs_eq]
  · -- Scaling fails: testing `A_i(t) = t • id` as `t → 0⁺` or `t → ∞` forces `C = ⊤`.
    have hC_top : C = ⊤ := by
      by_contra hC_ne
      set α : ℝ := (Module.finrank ℝ E : ℝ) - ∑ i, c i * (Module.finrank ℝ (F i) : ℝ)
      have hα_ne : α ≠ 0 := sub_ne_zero.mpr (Ne.symm hscale)
      let M₁ := brascampLiebDatumOp B c (fun _ => LinearMap.id)
      have hM₁_pos : 0 < LinearMap.det M₁ := (hM_posDef _ fun _ => IsPosDef.id).det_pos
      have hbound : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal ((2 * Real.pi / t) ^ (α / 2) * (LinearMap.det M₁) ^ (-(1 / 2 : ℝ))) ≤ C :=
        fun t ht => by
        let At : ∀ i, F i →ₗ[ℝ] F i := fun _ => t • LinearMap.id
        have hAt : ∀ i, IsPosDef (At i) := fun _ => IsPosDef.id.smul ht
        have htest := hgauss_test At hAt
        have hMt : brascampLiebDatumOp B c At = t • M₁ := by
          ext x
          simp only [brascampLiebDatumOp, At, M₁, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.id_apply, map_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, mul_comm]
        have hdetMt : LinearMap.det (brascampLiebDatumOp B c At) =
            t ^ (Module.finrank ℝ E : ℝ) * LinearMap.det M₁ := by
          rw [hMt, LinearMap.det_smul, Real.rpow_natCast]
        have hdetAt : ∀ i, LinearMap.det (At i) = t ^ (Module.finrank ℝ (F i) : ℝ) := fun i => by
          simp [At, LinearMap.det_smul, Real.rpow_natCast]
        rw [lintegral_exp_neg_inner_posDef (hM_posDef At hAt)] at htest
        have hdenom_pos : 0 < (2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) *
            ∏ i, (LinearMap.det (At i)) ^ (-(c i / 2)) :=
          mul_pos (by positivity)
            (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hAt i).det_pos _)
        have hdiv := ENNReal.div_le_of_le_mul htest
        rw [← ENNReal.ofReal_div_of_pos hdenom_pos] at hdiv
        convert hdiv using 2
        rw [hdetMt]
        simp_rw [hdetAt]
        have hprod_t : ∏ i, (t ^ (Module.finrank ℝ (F i) : ℝ)) ^ (-(c i / 2)) =
            t ^ (-(∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) := by
          have h1 : ∀ i, (t ^ (Module.finrank ℝ (F i) : ℝ)) ^ (-(c i / 2)) =
              t ^ (-(c i * (Module.finrank ℝ (F i) : ℝ)) / 2) := fun i => by
            rw [← Real.rpow_mul ht.le]; congr 1; ring
          simp_rw [h1, ← Real.rpow_sum_of_pos ht, ← Finset.sum_div, Finset.sum_neg_distrib]
        rw [hprod_t, Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hM₁_pos.le,
          ← Real.rpow_mul ht.le, Real.div_rpow (by positivity) ht.le]
        have hpi_div : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) /
            (2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) =
            (2 * Real.pi) ^ (α / 2) := by
          rw [← Real.rpow_sub (by positivity : (0 : ℝ) < 2 * Real.pi)]
          congr 1; dsimp only [α]; ring
        have ht_div : t ^ ((Module.finrank ℝ E : ℝ) * -(1 / 2 : ℝ)) /
            t ^ (-(∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) = (t ^ (α / 2))⁻¹ := by
          rw [← Real.rpow_sub ht, ← Real.rpow_neg ht.le]
          congr 1; dsimp only [α]; ring
        calc
          (2 * Real.pi) ^ (α / 2) / t ^ (α / 2) * LinearMap.det M₁ ^ (-(1 / 2 : ℝ))
              = (2 * Real.pi) ^ (α / 2) * (t ^ (α / 2))⁻¹ * LinearMap.det M₁ ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv]
          _ = ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) /
                (2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2)) *
              (t ^ ((Module.finrank ℝ E : ℝ) * -(1 / 2 : ℝ)) /
                t ^ (-(∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2)) *
              LinearMap.det M₁ ^ (-(1 / 2 : ℝ)) := by rw [hpi_div, ht_div]
          _ = (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
                (t ^ ((Module.finrank ℝ E : ℝ) * -(1 / 2 : ℝ)) *
                  LinearMap.det M₁ ^ (-(1 / 2 : ℝ))) /
              ((2 * Real.pi) ^ ((∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2) *
                t ^ (-(∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) / 2)) := by ring
      have hreal_bound : ∀ t : ℝ, 0 < t →
          (2 * Real.pi / t) ^ (α / 2) * (LinearMap.det M₁) ^ (-(1 / 2 : ℝ)) ≤ C.toReal :=
        fun t ht => by
          have h1 := ENNReal.toReal_mono hC_ne (hbound t ht)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      set K : ℝ := (max C.toReal 1 + 1) * (LinearMap.det M₁) ^ (1 / 2 : ℝ)
      have hK_pos : 0 < K := mul_pos (by linarith [le_max_right C.toReal 1])
        (Real.rpow_pos_of_pos hM₁_pos _)
      let t₀ : ℝ := 2 * Real.pi / (K ^ ((α / 2)⁻¹))
      have ht₀_pos : 0 < t₀ := div_pos (by positivity) (Real.rpow_pos_of_pos hK_pos _)
      have hval : (2 * Real.pi / t₀) ^ (α / 2) * (LinearMap.det M₁) ^ (-(1 / 2 : ℝ)) =
          max C.toReal 1 + 1 := by
        have h1 : 2 * Real.pi / t₀ = K ^ ((α / 2)⁻¹) := by
          dsimp only [t₀]; field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos hK_pos _).ne']
        rw [h1, ← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ (div_ne_zero hα_ne two_ne_zero),
          Real.rpow_one]
        dsimp only [K]
        rw [mul_assoc, ← Real.rpow_add hM₁_pos]
        have h0 : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by ring
        rw [h0, Real.rpow_zero, mul_one]
      have hle := hreal_bound t₀ ht₀_pos
      rw [hval] at hle
      linarith [le_max_left C.toReal 1]
    rw [hC_top]; exact le_top

/-- Restricted linear maps `B₁ i : V →ₗ[ℝ] V.map (B i)` along a subspace `V ≤ E`. -/
@[expose]
noncomputable def restrictDatum (B : ∀ i, E →ₗ[ℝ] F i) (V : Submodule ℝ E) (i : ι) :
    V →ₗ[ℝ] V.map (B i) :=
  (B i).restrict (p := V) (q := V.map (B i)) (fun _ hx => Submodule.mem_map_of_mem hx)

/-- Orthogonal-quotient linear maps `B₂ i : Vᗮ →ₗ[ℝ] (V.map (B i))ᗮ` along a subspace `V ≤ E`. -/
@[expose]
noncomputable def quotientDatum (B : ∀ i, E →ₗ[ℝ] F i) (V : Submodule ℝ E) (i : ι) :
    Vᗮ →ₗ[ℝ] (V.map (B i))ᗮ :=
  ((V.map (B i))ᗮ.orthogonalProjectionOnto.toLinearMap).comp ((B i).comp Vᗮ.subtype)

/-- Reusable block-scaling limit lemma: for any subspace `V ≤ E` and positive-definite
`A₁ i` on `W i = V.map (B i)` and `A₂ i` on `(W i)ᗮ`, rescaling `A_i(t) = t • A₁ i ⊕ A₂ i`
and conjugating `M(t)` by `S(t) = t^{-1/2} • id_V ⊕ id_{Vᗮ}` yields
`t^{-dim V} * det M(t) → det M₁ * det M₂` as `t → 0⁺`. -/
private lemma tendsto_det_scaled_block (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ)
    (V : Submodule ℝ E)
    (A₁ : ∀ i, V.map (B i) →ₗ[ℝ] V.map (B i)) (hA₁ : ∀ i, IsPosDef (A₁ i))
    (A₂ : ∀ i, (V.map (B i))ᗮ →ₗ[ℝ] (V.map (B i))ᗮ) (hA₂ : ∀ i, IsPosDef (A₂ i)) :
    let At : ℝ → ∀ i, F i →ₗ[ℝ] F i := fun t i => blockDiag (V.map (B i)) (t • A₁ i) (A₂ i)
    let M₁ := brascampLiebDatumOp (restrictDatum B V) c A₁
    let M₂ := brascampLiebDatumOp (quotientDatum B V) c A₂
    (∀ t > 0, ∀ i, IsPosDef (At t i)) ∧
    (∀ t > 0, ∀ i, LinearMap.det (At t i) =
      t ^ (Module.finrank ℝ (V.map (B i)) : ℝ) * LinearMap.det (A₁ i) * LinearMap.det (A₂ i)) ∧
    Tendsto (fun t : ℝ => t ^ (-(Module.finrank ℝ V : ℝ)) *
        LinearMap.det (brascampLiebDatumOp B c (At t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (LinearMap.det M₁ * LinearMap.det M₂)) := by
  intro At M₁ M₂
  refine ⟨fun t ht i => blockDiag_isPosDef _ ((hA₁ i).smul ht) (hA₂ i),
    fun t ht i => ?_, ?_⟩
  · dsimp only [At]
    rw [det_blockDiag, LinearMap.det_smul, Real.rpow_natCast]
  · -- Define `S(t) = t^{-1/2} • id_V ⊕ id_{Vᗮ}` on `E`.
    let St : ℝ → E →ₗ[ℝ] E := fun t =>
      blockDiag V (t ^ (-(1 / 2 : ℝ)) • LinearMap.id) LinearMap.id
    have hSt_symm : ∀ t : ℝ, (St t).IsSymmetric := fun t x y => by
      rw [inner_blockDiag]
      conv_rhs => rw [real_inner_comm, inner_blockDiag]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (V.orthogonalProjectionOnto x),
        real_inner_comm (Vᗮ.orthogonalProjectionOnto x)]
    have hSt_det_sq : ∀ t > 0,
        LinearMap.det (St t) * LinearMap.det (St t) = t ^ (-(Module.finrank ℝ V : ℝ)) :=
      fun t ht => by
        dsimp only [St]
        rw [det_blockDiag, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one,
          ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; ring
    -- Build the smooth quadratic family `Q(s)` for `s ∈ ℝ` such that `Q(√t) = S(t) M(t) S(t)`
    -- for `t > 0` and `Q(0) = blockDiag V M₁ M₂`.
    let Qs : ℝ → E →ₗ[ℝ] E := fun s =>
      ∑ i : ι, c i • (
        let L₁ : E →ₗ[ℝ] V.map (B i) :=
          (restrictDatum B V i).comp V.orthogonalProjectionOnto.toLinearMap +
          s • ((V.map (B i)).orthogonalProjectionOnto.toLinearMap.comp
            ((B i).comp Vᗮ.starProjection.toLinearMap))
        let L₂ : E →ₗ[ℝ] (V.map (B i))ᗮ :=
          (quotientDatum B V i).comp Vᗮ.orthogonalProjectionOnto.toLinearMap
        LinearMap.adjoint L₁ ∘ₗ A₁ i ∘ₗ L₁ + LinearMap.adjoint L₂ ∘ₗ A₂ i ∘ₗ L₂)
    have hQs_eq : ∀ t > 0, Qs (Real.sqrt t) = St t ∘ₗ brascampLiebDatumOp B c (At t) ∘ₗ St t :=
      fun t ht => by
        refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hSt_symm t,
          inner_brascampLiebDatumOp]
        simp only [Qs, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.comp_apply, sum_inner, inner_smul_left, RCLike.conj_to_real, inner_add_left,
          LinearMap.adjoint_inner_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        dsimp only [At]
        rw [inner_blockDiag]
        simp only [LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real]
        have hBSt_proj1 : ∀ z : E,
            (V.map (B i)).orthogonalProjectionOnto (B i (St t z)) =
              t ^ (-(1 / 2 : ℝ)) • (restrictDatum B V i (V.orthogonalProjectionOnto z) +
                Real.sqrt t • (V.map (B i)).orthogonalProjectionOnto
                  (B i (Vᗮ.orthogonalProjectionOnto z : E))) := fun z => by
          dsimp only [St]
          rw [blockDiag_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
            Submodule.coe_smul_of_tower, map_add, map_smul, map_add, map_smul]
          have hmem : B i (V.orthogonalProjectionOnto z : E) =
              (restrictDatum B V i (V.orthogonalProjectionOnto z) : F i) := rfl
          have hproj1 :
              (V.map (B i)).orthogonalProjectionOnto (B i (V.orthogonalProjectionOnto z : E)) =
              restrictDatum B V i (V.orthogonalProjectionOnto z) := by
            rw [hmem, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
          rw [hproj1, smul_add, smul_smul]
          congr 2
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
          have h0 : -(1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by ring
          rw [h0, Real.rpow_zero, one_smul]
        have hBSt_proj2 : ∀ z : E,
            (V.map (B i))ᗮ.orthogonalProjectionOnto (B i (St t z)) =
              quotientDatum B V i (Vᗮ.orthogonalProjectionOnto z) := fun z => by
          dsimp only [St]
          rw [blockDiag_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
            Submodule.coe_smul_of_tower, map_add, map_smul, map_add, map_smul]
          have h0 :
              (V.map (B i))ᗮ.orthogonalProjectionOnto (B i (V.orthogonalProjectionOnto z : E)) =
                0 := by
            rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
            exact Submodule.mem_map_of_mem (V.orthogonalProjectionOnto z).2
          rw [h0, smul_zero, zero_add]; rfl
        rw [hBSt_proj1 x, hBSt_proj1 y, hBSt_proj2 x, hBSt_proj2 y,
          map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have ht_cancel : t * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) = 1 := by
          rw [← Real.rpow_add ht]
          have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by ring
          rw [h1, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
        rw [← mul_assoc (t ^ (-(1 / 2 : ℝ))), ← mul_assoc t, ht_cancel, one_mul]; rfl
    have hQs_zero : Qs 0 = blockDiag V M₁ M₂ := by
      refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
      rw [inner_blockDiag, inner_brascampLiebDatumOp, inner_brascampLiebDatumOp]
      simp only [Qs, zero_smul, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.comp_apply, sum_inner, inner_smul_left,
        RCLike.conj_to_real, inner_add_left, LinearMap.adjoint_inner_left]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i * (⟪A₁ i (restrictDatum B V i (V.orthogonalProjectionOnto x)),
          restrictDatum B V i (V.orthogonalProjectionOnto y)⟫ +
        ⟪A₂ i (quotientDatum B V i (Vᗮ.orthogonalProjectionOnto x)),
          quotientDatum B V i (Vᗮ.orthogonalProjectionOnto y)⟫) = _
      ring
    -- Continuity of `s ↦ (Qs s).toContinuousLinearMap` (quadratic polynomial in `s`).
    have hQs_cont : Continuous (fun s : ℝ => (Qs s).toContinuousLinearMap) := by
      let P₁ : ∀ i, E →ₗ[ℝ] V.map (B i) := fun i =>
        (restrictDatum B V i).comp V.orthogonalProjectionOnto.toLinearMap
      let R₁ : ∀ i, E →ₗ[ℝ] V.map (B i) := fun i =>
        (V.map (B i)).orthogonalProjectionOnto.toLinearMap.comp
          ((B i).comp Vᗮ.starProjection.toLinearMap)
      let P₂ : ∀ i, E →ₗ[ℝ] (V.map (B i))ᗮ := fun i =>
        (quotientDatum B V i).comp Vᗮ.orthogonalProjectionOnto.toLinearMap
      let Q₀ : ι → E →L[ℝ] E := fun i =>
        (LinearMap.adjoint (P₁ i) ∘ₗ A₁ i ∘ₗ P₁ i +
          LinearMap.adjoint (P₂ i) ∘ₗ A₂ i ∘ₗ P₂ i).toContinuousLinearMap
      let Q₁ : ι → E →L[ℝ] E := fun i =>
        (LinearMap.adjoint (P₁ i) ∘ₗ A₁ i ∘ₗ R₁ i +
          LinearMap.adjoint (R₁ i) ∘ₗ A₁ i ∘ₗ P₁ i).toContinuousLinearMap
      let Q₂ : ι → E →L[ℝ] E := fun i =>
        (LinearMap.adjoint (R₁ i) ∘ₗ A₁ i ∘ₗ R₁ i).toContinuousLinearMap
      have hexp : (fun s : ℝ => (Qs s).toContinuousLinearMap) =
          fun s : ℝ => ∑ i : ι, c i • (Q₀ i + s • Q₁ i + (s ^ 2) • Q₂ i) := by
        ext s x
        simp only [Qs, Q₀, Q₁, Q₂, P₁, R₁, P₂, sum_apply, smul_apply, add_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.add_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_add, smul_smul, sq]
        abel
      rw [hexp]
      exact continuous_finsetSum Finset.univ fun i _ => by fun_prop
    have hdet_cont : Continuous (fun s : ℝ => LinearMap.det (Qs s)) :=
      continuous_det_clm.comp hQs_cont
    have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have htend_Q : Tendsto (fun t : ℝ => LinearMap.det (Qs (Real.sqrt t))) (𝓝[>] (0 : ℝ))
        (𝓝 (LinearMap.det M₁ * LinearMap.det M₂)) := by
      have h1 := (hdet_cont.tendsto 0).comp hsqrt_tend
      rwa [hQs_zero, det_blockDiag] at h1
    refine htend_Q.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hQs_eq t ht, LinearMap.det_comp, LinearMap.det_comp]
    calc
      LinearMap.det (St t) * (LinearMap.det (brascampLiebDatumOp B c (At t)) *
          LinearMap.det (St t))
          = (LinearMap.det (St t) * LinearMap.det (St t)) *
              LinearMap.det (brascampLiebDatumOp B c (At t)) := by ring
      _ = t ^ (-(Module.finrank ℝ V : ℝ)) *
            LinearMap.det (brascampLiebDatumOp B c (At t)) := by rw [hSt_det_sq t ht]

/-- Necessary BCCT scaling condition: `brascampLiebGaussianConst B c < ⊤` implies
`∑ i, c i * dim (F i) = dim E`. -/
lemma sum_mul_finrank_of_brascampLiebGaussianConst_lt_top
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hfin : brascampLiebGaussianConst B c < ⊤) :
    ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ) := by
  let M₁ := brascampLiebDatumOp B c (fun _ => LinearMap.id)
  have hM₁_det_pos : 0 < LinearMap.det M₁ := by
    by_contra hle
    push Not at hle
    have hbl := le_brascampLiebGaussianConst B c (fun _ => LinearMap.id) (fun _ => IsPosDef.id)
    have hnum_pos :
        (0 : ℝ≥0∞) < ∏ i, ENNReal.ofReal (LinearMap.det (LinearMap.id : F i →ₗ[ℝ] F i)) ^ c i := by
      simp
    have htop : ((∏ i, ENNReal.ofReal (LinearMap.det (LinearMap.id : F i →ₗ[ℝ] F i)) ^ c i) /
        ENNReal.ofReal (LinearMap.det M₁)) ^ (1 / 2 : ℝ) = ⊤ := by
      rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.div_zero hnum_pos.ne',
        ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop] at hbl
    exact hfin.ne (top_unique hbl)
  by_contra hne
  set α : ℝ := ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) - (Module.finrank ℝ E : ℝ)
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr hne
  have hbound : ∀ t : ℝ, 0 < t →
      (t ^ α / LinearMap.det M₁) ^ (1 / 2 : ℝ) ≤ (brascampLiebGaussianConst B c).toReal :=
    fun t ht => by
      let At : ∀ i, F i →ₗ[ℝ] F i := fun _ => t • LinearMap.id
      have hbl := le_brascampLiebGaussianConst B c At (fun _ => IsPosDef.id.smul ht)
      have hMt : brascampLiebDatumOp B c At = t • M₁ := by
        ext x
        simp only [brascampLiebDatumOp, At, M₁, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.id_apply, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul, mul_comm]
      have hdetMt : LinearMap.det (brascampLiebDatumOp B c At) =
          t ^ (Module.finrank ℝ E : ℝ) * LinearMap.det M₁ := by
        rw [hMt, LinearMap.det_smul, Real.rpow_natCast]
      have hnum : ∏ i, ENNReal.ofReal (LinearMap.det (At i)) ^ c i =
          ENNReal.ofReal (t ^ (∑ i, c i * (Module.finrank ℝ (F i) : ℝ))) := by
        have hfac : ∀ i, ENNReal.ofReal (LinearMap.det (At i)) ^ c i =
            ENNReal.ofReal (t ^ (c i * (Module.finrank ℝ (F i) : ℝ))) := fun i => by
          rw [show LinearMap.det (At i) = t ^ (Module.finrank ℝ (F i) : ℝ) by
            simp [At, LinearMap.det_smul, Real.rpow_natCast],
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
            ← Real.rpow_mul ht.le, mul_comm]
        simp_rw [hfac]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos ht _).le),
          ← Real.rpow_sum_of_pos ht]
      rw [hnum, hdetMt, ← ENNReal.ofReal_div_of_pos
        (mul_pos (Real.rpow_pos_of_pos ht _) hM₁_det_pos),
        ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos ht _)
          (mul_pos (Real.rpow_pos_of_pos ht _) hM₁_det_pos))] at hbl
      have hreal := ENNReal.toReal_mono hfin.ne hbl
      rw [ENNReal.toReal_ofReal (by positivity)] at hreal
      convert hreal using 2
      rw [← div_div, ← Real.rpow_sub ht]
  set K : ℝ := (max (brascampLiebGaussianConst B c).toReal 1 + 1) ^ 2 * LinearMap.det M₁
  have hK_pos : 0 < K := by
    have h1 : 0 < max (brascampLiebGaussianConst B c).toReal 1 + 1 := by
      linarith [le_max_right (brascampLiebGaussianConst B c).toReal 1]
    exact mul_pos (sq_pos_of_pos h1) hM₁_det_pos
  let t₀ : ℝ := K ^ α⁻¹
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hK_pos _
  have hval : (t₀ ^ α / LinearMap.det M₁) ^ (1 / 2 : ℝ) =
      max (brascampLiebGaussianConst B c).toReal 1 + 1 := by
    have h1 : t₀ ^ α = K := by
      dsimp only [t₀]
      rw [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hα_ne, Real.rpow_one]
    rw [h1]
    dsimp only [K]
    rw [mul_div_cancel_right₀ _ hM₁_det_pos.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith [le_max_right (brascampLiebGaussianConst B c).toReal 1])]
    norm_num
  have hle := hbound t₀ ht₀_pos
  rw [hval] at hle
  linarith [le_max_left (brascampLiebGaussianConst B c).toReal 1]

/-- Necessary BCCT subspace condition: `brascampLiebGaussianConst B c < ⊤` implies
`dim V ≤ ∑ i, c i * dim (V.map (B i))` for every subspace `V ≤ E`. -/
lemma finrank_le_sum_map_of_brascampLiebGaussianConst_lt_top
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (hfin : brascampLiebGaussianConst B c < ⊤) (V : Submodule ℝ E) :
    (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ) := by
  by_contra hlt
  push Not at hlt
  set β : ℝ := (Module.finrank ℝ V : ℝ) - ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)
  have hβ_pos : 0 < β := sub_pos.mpr hlt
  obtain ⟨hAt_pos, hAt_det, htend⟩ := tendsto_det_scaled_block B c V
    (fun _ => LinearMap.id) (fun _ => IsPosDef.id)
    (fun _ => LinearMap.id) (fun _ => IsPosDef.id)
  let At : ℝ → ∀ i, F i →ₗ[ℝ] F i := fun t i =>
    blockDiag (V.map (B i)) (t • LinearMap.id) LinearMap.id
  -- For `t > 0`, `det (brascampLiebDatumOp B c (At t)) > 0` because `BL_g < ⊤`.
  have hdet_pos : ∀ t > 0, 0 < LinearMap.det (brascampLiebDatumOp B c (At t)) := fun t ht => by
    by_contra hle
    push Not at hle
    have hbl := le_brascampLiebGaussianConst B c (At t) (hAt_pos t ht)
    have hnum_ne : (∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hAt_pos t ht i).det_pos)
          ENNReal.ofReal_ne_top).ne'
    have htop : ((∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i) /
        ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c (At t)))) ^ (1 / 2 : ℝ) = ⊤ := by
      rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.div_zero hnum_ne,
        ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop] at hbl
    exact hfin.ne (top_unique hbl)
  -- `t^{-dim V} * det M(t)` converges as `t → 0⁺`, hence is eventually bounded by some `K > 0`.
  let L := LinearMap.det (brascampLiebDatumOp (restrictDatum B V) c (fun _ => LinearMap.id)) *
    LinearMap.det (brascampLiebDatumOp (quotientDatum B V) c (fun _ => LinearMap.id))
  set K : ℝ := max L 0 + 1
  have hK_pos : 0 < K := by positivity
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t ^ (-(Module.finrank ℝ V : ℝ)) * LinearMap.det (brascampLiebDatumOp B c (At t)) ≤ K := by
    have hmem : Iio K ∈ 𝓝 L := Iio_mem_nhds (by dsimp only [K]; linarith [le_max_left L 0])
    filter_upwards [htend hmem] with t ht
    exact le_of_lt ht
  -- On the other hand, `t^{-β} / K ≤ (BL_g.toReal)^2` for all sufficiently small `t > 0`.
  have hev_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t ^ (-β) / K ≤ (brascampLiebGaussianConst B c).toReal ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hev_le] with t (ht : 0 < t) hKt
    have hdet_t := hdet_pos t ht
    have hbl := le_brascampLiebGaussianConst B c (At t) (hAt_pos t ht)
    have hnum : ∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i =
        ENNReal.ofReal (t ^ (∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ))) := by
      have hfac : ∀ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i =
          ENNReal.ofReal (t ^ (c i * (Module.finrank ℝ (V.map (B i)) : ℝ))) := fun i => by
        rw [hAt_det t ht i, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
          ← Real.rpow_mul ht.le, mul_comm]
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos ht _).le),
        ← Real.rpow_sum_of_pos ht]
    rw [hnum, ← ENNReal.ofReal_div_of_pos hdet_t,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos ht _) hdet_t)] at hbl
    have hreal := ENNReal.toReal_mono hfin.ne hbl
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hsq : t ^ (∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) /
        LinearMap.det (brascampLiebDatumOp B c (At t)) ≤
        (brascampLiebGaussianConst B c).toReal ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hreal 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
    have hdet_le : LinearMap.det (brascampLiebDatumOp B c (At t)) ≤
        K * t ^ (Module.finrank ℝ V : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hKt
        (Real.rpow_pos_of_pos ht (Module.finrank ℝ V : ℝ)).le
      rw [mul_right_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul] at h1
      exact h1
    have hstep : t ^ (-β) / K ≤
        t ^ (∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) /
          LinearMap.det (brascampLiebDatumOp B c (At t)) := by
      have heq : t ^ (-β) / K =
          t ^ (∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) /
            (K * t ^ (Module.finrank ℝ V : ℝ)) := by
        rw [div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub ht]
        congr 2; dsimp only [β]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht _).le hdet_t hdet_le
    exact hstep.trans hsq
  -- Choose a small `t > 0` where `t ^ (-β) / K > BL_g.toReal ^ 2`.
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_bound
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_bound
  set M : ℝ := ((brascampLiebGaussianConst B c).toReal ^ 2 + 1) * K
  have hM_pos : 0 < M := mul_pos (by positivity) hK_pos
  let t₀ : ℝ := min (δ / 2) ((M ^ β⁻¹)⁻¹)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (inv_pos.mpr (Real.rpow_pos_of_pos hM_pos _))
  have ht₀_lt_δ : t₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht₀_le : t₀ ≤ (M ^ β⁻¹)⁻¹ := min_le_right _ _
  have hmem : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt_δ
  have hcontra := hδ hmem ht₀_pos
  have ht₀_pow : M ≤ t₀ ^ (-β) := by
    rw [Real.rpow_neg ht₀_pos.le, ← Real.inv_rpow ht₀_pos.le]
    have hinv : M ^ β⁻¹ ≤ t₀⁻¹ :=
      (le_inv_comm₀ (Real.rpow_pos_of_pos hM_pos _) ht₀_pos).mpr ht₀_le
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM_pos _).le hinv hβ_pos.le
    rwa [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow
  have hdiv_ge : (brascampLiebGaussianConst B c).toReal ^ 2 + 1 ≤ t₀ ^ (-β) / K := by
    have h1 := div_le_div_of_nonneg_right ht₀_pow hK_pos.le
    rwa [show M / K = (brascampLiebGaussianConst B c).toReal ^ 2 + 1 by
      dsimp only [M]; exact mul_div_cancel_right₀ _ hK_pos.ne'] at h1
  linarith

omit [FiniteDimensional ℝ E] in
/-- The BCCT scaling and subspace conditions (at `V = ⊤`) imply every `B i` is surjective. -/
lemma surjective_of_bcct
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hscale : ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ))
    (hsub : ∀ V : Submodule ℝ E,
      (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :
    ∀ i, Function.Surjective (B i) := by
  have htop := hsub ⊤
  rw [finrank_top] at htop
  have hmap_le : ∀ i, (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ) ≤
      (Module.finrank ℝ (F i) : ℝ) := fun i =>
    Nat.cast_le.mpr (Submodule.finrank_le _)
  have hdiff_sum : ∑ i, c i * ((Module.finrank ℝ (F i) : ℝ) -
      (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ)) = 0 := by
    have h1 : ∑ i, c i * ((Module.finrank ℝ (F i) : ℝ) -
        (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ)) ≤ 0 := by
      have hexp : ∑ i, c i * ((Module.finrank ℝ (F i) : ℝ) -
          (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ)) =
          (∑ i, c i * (Module.finrank ℝ (F i) : ℝ)) -
            ∑ i, c i * (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h2 : 0 ≤ ∑ i, c i * ((Module.finrank ℝ (F i) : ℝ) -
        (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sub_nonneg.mpr (hmap_le i))
    linarith
  intro i
  have hterm0 : c i * ((Module.finrank ℝ (F i) : ℝ) -
      (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc j).le
      (sub_nonneg.mpr (hmap_le j)))).mp hdiff_sum i (Finset.mem_univ i)
  have hdim_eq : Module.finrank ℝ (LinearMap.range (B i)) = Module.finrank ℝ (F i) := by
    have h0 : (Module.finrank ℝ (F i) : ℝ) -
        (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (hc i).ne'
    have hcast : (Module.finrank ℝ ((⊤ : Submodule ℝ E).map (B i)) : ℝ) =
        (Module.finrank ℝ (F i) : ℝ) := by linarith
    have hnat := Nat.cast_injective (R := ℝ) hcast
    rwa [Submodule.map_top] at hnat
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq hdim_eq

/-- For a geometric Brascamp–Lieb datum, the Gaussian constant equals `1`. -/
theorem brascampLiebGaussianConst_eq_one_of_geometric
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (h : IsGeometricBrascampLiebDatum B c) :
    brascampLiebGaussianConst B c = 1 := by
  refine le_antisymm ?_ ?_
  · let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let _ : ∀ i, MeasurableSpace (F i) := fun i => borel (F i)
    have : ∀ i, BorelSpace (F i) := fun _ => ⟨rfl⟩
    exact brascampLiebGaussianConst_le h.weight_pos fun f hf => by
      simpa [one_mul] using brascamp_lieb_geometric h hf
  · have hle := le_brascampLiebGaussianConst B c (fun _ => LinearMap.id) (fun _ => IsPosDef.id)
    have hM_id : brascampLiebDatumOp B c (fun _ => LinearMap.id) = LinearMap.id := by
      simpa [brascampLiebDatumOp] using h.sum_adjoint_comp
    simpa [hM_id] using hle

end GaussianConst

/-! ### 3. Critical Subspace Factorization -/

section CriticalSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]

/-- Supermultiplicativity of the Gaussian Brascamp–Lieb constant across a critical subspace `V`
(`dim V = ∑ i, c i * dim (V.map (B i))`). -/
lemma brascampLiebGaussianConst_mul_le_of_critical
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (V : Submodule ℝ E)
    (hcrit : (Module.finrank ℝ V : ℝ) = ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :
    brascampLiebGaussianConst (restrictDatum B V) c *
      brascampLiebGaussianConst (quotientDatum B V) c ≤
        brascampLiebGaussianConst B c := by
  by_cases htop : brascampLiebGaussianConst B c = ⊤
  · rw [htop]; exact le_top
  have hfin : brascampLiebGaussianConst B c < ⊤ := lt_top_iff_ne_top.mpr htop
  unfold brascampLiebGaussianConst
  rw [ENNReal.iSup_mul]
  refine iSup_le fun A₁ => ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun hA₁ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun A₂ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hA₂ => ?_
  change _ ≤ brascampLiebGaussianConst B c
  obtain ⟨hAt_pos, hAt_det, htend⟩ := tendsto_det_scaled_block B c V A₁ hA₁ A₂ hA₂
  let At : ℝ → ∀ i, F i →ₗ[ℝ] F i := fun t i =>
    blockDiag (V.map (B i)) (t • A₁ i) (A₂ i)
  let M₁ := brascampLiebDatumOp (restrictDatum B V) c A₁
  let M₂ := brascampLiebDatumOp (quotientDatum B V) c A₂
  have hdet_pos : ∀ t > 0, 0 < LinearMap.det (brascampLiebDatumOp B c (At t)) := fun t ht => by
    by_contra hle
    push Not at hle
    have hbl := le_brascampLiebGaussianConst B c (At t) (hAt_pos t ht)
    have hnum_ne : (∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hAt_pos t ht i).det_pos)
          ENNReal.ofReal_ne_top).ne'
    have htop' : ((∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i) /
        ENNReal.ofReal (LinearMap.det (brascampLiebDatumOp B c (At t)))) ^ (1 / 2 : ℝ) = ⊤ := by
      rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.div_zero hnum_ne,
        ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop'] at hbl
    exact hfin.ne (top_unique hbl)
  set P₁ : ℝ := ∏ i, (LinearMap.det (A₁ i)) ^ c i
  set P₂ : ℝ := ∏ i, (LinearMap.det (A₂ i)) ^ c i
  have hP₁_pos : 0 < P₁ := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA₁ i).det_pos _
  have hP₂_pos : 0 < P₂ := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA₂ i).det_pos _
  -- For every `t > 0`, `(P₁ * P₂) / (t^{-dim V} * det M(t)) ≤ BL_g.toReal ^ 2`.
  have hreal_bound : ∀ t > 0,
      P₁ * P₂ ≤ (brascampLiebGaussianConst B c).toReal ^ 2 *
        (t ^ (-(Module.finrank ℝ V : ℝ)) * LinearMap.det (brascampLiebDatumOp B c (At t))) :=
    fun t ht => by
      have hdet_t := hdet_pos t ht
      have hbl := le_brascampLiebGaussianConst B c (At t) (hAt_pos t ht)
      have hnum : ∏ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i =
          ENNReal.ofReal (t ^ (Module.finrank ℝ V : ℝ) * (P₁ * P₂)) := by
        have hfac : ∀ i, ENNReal.ofReal (LinearMap.det (At t i)) ^ c i =
            ENNReal.ofReal (t ^ (c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) *
              ((LinearMap.det (A₁ i)) ^ c i * (LinearMap.det (A₂ i)) ^ c i)) := fun i => by
          rw [hAt_det t ht i, ENNReal.ofReal_rpow_of_pos
            (mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (hA₁ i).det_pos) (hA₂ i).det_pos)]
          congr 1
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_pos_of_pos ht _).le (hA₁ i).det_pos.le)
            (hA₂ i).det_pos.le,
            Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (hA₁ i).det_pos.le,
            ← Real.rpow_mul ht.le, mul_comm (Module.finrank ℝ (V.map (B i)) : ℝ) (c i), mul_assoc]
        simp_rw [hfac]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
          exact mul_nonneg (Real.rpow_pos_of_pos ht _).le
            (mul_nonneg (Real.rpow_pos_of_pos (hA₁ i).det_pos _).le
              (Real.rpow_pos_of_pos (hA₂ i).det_pos _).le))]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          ← Real.rpow_sum_of_pos ht, ← hcrit]
      rw [hnum, ← ENNReal.ofReal_div_of_pos hdet_t,
        ENNReal.ofReal_rpow_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos ht _)
          (mul_pos hP₁_pos hP₂_pos)) hdet_t)] at hbl
      have hreal := ENNReal.toReal_mono hfin.ne hbl
      rw [ENNReal.toReal_ofReal (by positivity)] at hreal
      have hsq : t ^ (Module.finrank ℝ V : ℝ) * (P₁ * P₂) /
          LinearMap.det (brascampLiebDatumOp B c (At t)) ≤
          (brascampLiebGaussianConst B c).toReal ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hreal 2
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
      have hmul := mul_le_mul_of_nonneg_right hsq hdet_t.le
      rw [div_mul_cancel₀ _ hdet_t.ne'] at hmul
      have hscale := mul_le_mul_of_nonneg_left hmul
        (Real.rpow_pos_of_pos ht (-(Module.finrank ℝ V : ℝ))).le
      calc
        P₁ * P₂ = t ^ (-(Module.finrank ℝ V : ℝ)) * (t ^ (Module.finrank ℝ V : ℝ) * (P₁ * P₂)) := by
          rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ t ^ (-(Module.finrank ℝ V : ℝ)) *
              ((brascampLiebGaussianConst B c).toReal ^ 2 *
                LinearMap.det (brascampLiebDatumOp B c (At t))) := hscale
        _ = (brascampLiebGaussianConst B c).toReal ^ 2 *
              (t ^ (-(Module.finrank ℝ V : ℝ)) *
                LinearMap.det (brascampLiebDatumOp B c (At t))) := by ring
  -- Pass to the limit as `t → 0⁺`.
  have hlim : P₁ * P₂ ≤ (brascampLiebGaussianConst B c).toReal ^ 2 *
      (LinearMap.det M₁ * LinearMap.det M₂) :=
    ge_of_tendsto (htend.const_mul ((brascampLiebGaussianConst B c).toReal ^ 2))
      (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using hreal_bound t ht)
  -- `M₁` and `M₂` are symmetric PSD, so `det M₁ ≥ 0` and `det M₂ ≥ 0`.
  have hdetM₁_nn : 0 ≤ LinearMap.det M₁ :=
    det_nonneg_of_isSymmetric_nonneg (brascampLiebDatumOp_isSymmetric _ _ fun i => (hA₁ i).1)
      (inner_brascampLiebDatumOp_nonneg _ (fun i => (hc i).le) hA₁)
  have hdetM₂_nn : 0 ≤ LinearMap.det M₂ :=
    det_nonneg_of_isSymmetric_nonneg (brascampLiebDatumOp_isSymmetric _ _ fun i => (hA₂ i).1)
      (inner_brascampLiebDatumOp_nonneg _ (fun i => (hc i).le) hA₂)
  have hprodM_pos : 0 < LinearMap.det M₁ * LinearMap.det M₂ := by
    by_contra hle
    push Not at hle
    have h0 : LinearMap.det M₁ * LinearMap.det M₂ = 0 :=
      le_antisymm hle (mul_nonneg hdetM₁_nn hdetM₂_nn)
    rw [h0, mul_zero] at hlim
    linarith [mul_pos hP₁_pos hP₂_pos]
  have hdetM₁_pos : 0 < LinearMap.det M₁ := by
    rcases hdetM₁_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at hprodM_pos; exact absurd hprodM_pos (lt_irrefl _)
    · exact hpos
  have hdetM₂_pos : 0 < LinearMap.det M₂ := by
    rcases hdetM₂_nn.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hprodM_pos; exact absurd hprodM_pos (lt_irrefl _)
    · exact hpos
  have hnum₁ : ∏ i, ENNReal.ofReal (LinearMap.det (A₁ i)) ^ c i = ENNReal.ofReal P₁ := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hA₁ i).det_pos.le _)]
    exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hA₁ i).det_pos
  have hnum₂ : ∏ i, ENNReal.ofReal (LinearMap.det (A₂ i)) ^ c i = ENNReal.ofReal P₂ := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hA₂ i).det_pos.le _)]
    exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hA₂ i).det_pos
  rw [hnum₁, hnum₂, ← ENNReal.ofReal_div_of_pos hdetM₁_pos, ← ENNReal.ofReal_div_of_pos hdetM₂_pos,
    ENNReal.ofReal_rpow_of_pos (div_pos hP₁_pos hdetM₁_pos),
    ENNReal.ofReal_rpow_of_pos (div_pos hP₂_pos hdetM₂_pos),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_toReal hfin.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_le : (P₁ / LinearMap.det M₁) * (P₂ / LinearMap.det M₂) ≤
      (brascampLiebGaussianConst B c).toReal ^ 2 := by
    rw [div_mul_div_comm]
    exact (div_le_iff₀ hprodM_pos).mpr hlim
  have hrpow := Real.rpow_le_rpow (by positivity) hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow

/-- Fubini + translation-invariance reduction across any subspace `V ≤ E`: if the Brascamp–Lieb
inequalities hold on `V` (with constant `C₁`) and on `Vᗮ` (with constant `C₂`), then the
Brascamp–Lieb inequality holds on `E` with constant `C₁ * C₂`. -/
lemma lintegral_prod_rpow_le_of_subspace_split
    [MeasurableSpace E] [BorelSpace E]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ}
    (V : Submodule ℝ E) {C₁ C₂ : ℝ≥0∞}
    (hBL₁ : ∀ (g : ∀ i, V.map (B i) → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ v : V, ∏ i, g i (restrictDatum B V i v) ^ c i ≤
        C₁ * ∏ i, (∫⁻ y : V.map (B i), g i y) ^ c i)
    (hBL₂ : ∀ (h : ∀ i, (V.map (B i))ᗮ → ℝ≥0∞), (∀ i, Measurable (h i)) →
      ∫⁻ u : Vᗮ, ∏ i, h i (quotientDatum B V i u) ^ c i ≤
        C₂ * ∏ i, (∫⁻ y : (V.map (B i))ᗮ, h i y) ^ c i)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      (C₁ * C₂) * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  let ψE := subspaceSplitProd V
  have hmpE : MeasurePreserving ψE volume volume := measurePreserving_subspaceSplitProd V
  have hmeas_prod : Measurable (fun p : V × Vᗮ =>
      ∏ i, f i (B i ((p.1 : E) + (p.2 : E))) ^ c i) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have harg : Measurable (fun p : V × Vᗮ => B i ((p.1 : E) + (p.2 : E))) :=
      ((B i).continuous_of_finiteDimensional.comp
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd))).measurable
    exact ((hf i).comp harg).pow_const (c i)
  have hsplitE : ∫⁻ x : E, ∏ i, f i (B i x) ^ c i =
      ∫⁻ u : Vᗮ, ∫⁻ v : V, ∏ i, f i (B i ((v : E) + (u : E))) ^ c i := by
    have h1 := hmpE.lintegral_comp hmeas_prod
    have h2 : ∫⁻ x : E, ∏ i, f i (B i x) ^ c i =
        ∫⁻ p : V × Vᗮ, ∏ i, f i (B i ((p.1 : E) + (p.2 : E))) ^ c i := by
      have heq : (fun x : E => ∏ i, f i (B i x) ^ c i) =
          (fun p : V × Vᗮ => ∏ i, f i (B i ((p.1 : E) + (p.2 : E))) ^ c i) ∘ ψE := by
        ext x
        change ∏ i, f i (B i x) ^ c i =
          ∏ i, f i (B i ((V.orthogonalProjectionOnto x : E) +
            (Vᗮ.orthogonalProjectionOnto x : E))) ^ c i
        rw [coe_orthogonalProjectionOnto_add_orthogonal]
      rw [heq]; exact h1
    rw [h2, Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_prod.aemeasurable]
  -- Define the marginal slice `h i : (V.map (B i))ᗮ → ℝ≥0∞`.
  let h : ∀ i, (V.map (B i))ᗮ → ℝ≥0∞ := fun i y₂ =>
    ∫⁻ y₁ : V.map (B i), f i ((y₁ : F i) + (y₂ : F i))
  have hh_meas : ∀ i, Measurable (h i) := fun i => by
    have hf_pair : Measurable (fun p : V.map (B i) × (V.map (B i))ᗮ =>
        f i ((p.1 : F i) + (p.2 : F i))) :=
      (hf i).comp ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).measurable
    exact hf_pair.lintegral_prod_left'
  -- Bound the inner `V`-integral for each fixed `u : Vᗮ` via `hBL₁` + translation invariance.
  have hinner : ∀ u : Vᗮ,
      ∫⁻ v : V, ∏ i, f i (B i ((v : E) + (u : E))) ^ c i ≤
        C₁ * ∏ i, h i (quotientDatum B V i u) ^ c i := fun u => by
    let w₁ : ∀ i, V.map (B i) := fun i => (V.map (B i)).orthogonalProjectionOnto (B i (u : E))
    let g : ∀ i, V.map (B i) → ℝ≥0∞ := fun i y₁ =>
      f i (((y₁ + w₁ i : V.map (B i)) : F i) + (quotientDatum B V i u : F i))
    have hg_meas : ∀ i, Measurable (g i) := fun i =>
      (hf i).comp (((continuous_subtype_val.comp (continuous_id.add continuous_const)).add
        continuous_const).measurable)
    have hpt : ∀ v : V, ∏ i, f i (B i ((v : E) + (u : E))) ^ c i =
        ∏ i, g i (restrictDatum B V i v) ^ c i := fun v => by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      have hdecomp : B i (u : E) = (w₁ i : F i) + (quotientDatum B V i u : F i) :=
        (coe_orthogonalProjectionOnto_add_orthogonal (V.map (B i)) (B i (u : E))).symm
      rw [map_add, hdecomp, Submodule.coe_add, add_assoc]; rfl
    have htrans : ∀ i, ∫⁻ y₁ : V.map (B i), g i y₁ = h i (quotientDatum B V i u) := fun i => by
      dsimp only [g, h]
      exact lintegral_add_right_eq_self
        (fun y₁ : V.map (B i) => f i ((y₁ : F i) + (quotientDatum B V i u : F i))) (w₁ i)
    simp_rw [hpt]
    calc
      ∫⁻ v : V, ∏ i, g i (restrictDatum B V i v) ^ c i
          ≤ C₁ * ∏ i, (∫⁻ y₁ : V.map (B i), g i y₁) ^ c i := hBL₁ g hg_meas
      _ = C₁ * ∏ i, h i (quotientDatum B V i u) ^ c i := by simp_rw [htrans]
  -- Evaluate `∫⁻ y₂, h i y₂ = ∫⁻ y : F i, f i y` via `subspaceSplitProd (V.map (B i))`.
  have hmarg : ∀ i, ∫⁻ y₂ : (V.map (B i))ᗮ, h i y₂ = ∫⁻ y : F i, f i y := fun i => by
    let ψF := subspaceSplitProd (V.map (B i))
    have hmpF : MeasurePreserving ψF volume volume :=
      measurePreserving_subspaceSplitProd (V.map (B i))
    have hf_pair : Measurable (fun p : V.map (B i) × (V.map (B i))ᗮ =>
        f i ((p.1 : F i) + (p.2 : F i))) :=
      (hf i).comp ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).measurable
    have h1 := hmpF.lintegral_comp hf_pair
    have h2 : ∫⁻ y : F i, f i y =
        ∫⁻ p : V.map (B i) × (V.map (B i))ᗮ, f i ((p.1 : F i) + (p.2 : F i)) := by
      have heq : f i = (fun p : V.map (B i) × (V.map (B i))ᗮ =>
          f i ((p.1 : F i) + (p.2 : F i))) ∘ ψF := by
        ext y
        change f i y = f i (((V.map (B i)).orthogonalProjectionOnto y : F i) +
          ((V.map (B i))ᗮ.orthogonalProjectionOnto y : F i))
        rw [coe_orthogonalProjectionOnto_add_orthogonal]
      conv_lhs => rw [heq]
      exact h1
    rw [h2, Measure.volume_eq_prod, lintegral_prod_symm _ hf_pair.aemeasurable]
  -- Combine outer integral with `hBL₂`.
  have hmeas_outer : Measurable (fun u : Vᗮ => ∏ i, h i (quotientDatum B V i u) ^ c i) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      ((hh_meas i).comp (quotientDatum B V i).continuous_of_finiteDimensional.measurable).pow_const
        (c i)
  calc
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i
        = ∫⁻ u : Vᗮ, ∫⁻ v : V, ∏ i, f i (B i ((v : E) + (u : E))) ^ c i := hsplitE
    _ ≤ ∫⁻ u : Vᗮ, C₁ * ∏ i, h i (quotientDatum B V i u) ^ c i :=
          lintegral_mono hinner
    _ = C₁ * ∫⁻ u : Vᗮ, ∏ i, h i (quotientDatum B V i u) ^ c i :=
          lintegral_const_mul C₁ hmeas_outer
    _ ≤ C₁ * (C₂ * ∏ i, (∫⁻ y₂ : (V.map (B i))ᗮ, h i y₂) ^ c i) := by
          gcongr; exact hBL₂ h hh_meas
    _ = (C₁ * C₂) * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
          simp_rw [hmarg, mul_assoc]

end CriticalSubspace

end

end ConvexGeom
