/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.IntegralInequalities.BrascampLiebGaussian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences

/-!
# General Higher-Rank Brascamp–Lieb Inequality and BCCT Finiteness Characterization

This module establishes the general (non-geometric, higher-rank) Brascamp–Lieb inequality
(Lieb 1990; Bennett–Carbery–Christ–Tao 2008): given finite-dimensional real inner product spaces
`E` and `F i` (`i : ι`), linear maps `B i : E →ₗ[ℝ] F i`, and positive weights `c i > 0`, the
optimal Brascamp–Lieb constant equals the Gaussian constant `brascampLiebGaussianConst B c`,
and is finite if and only if the Bennett–Carbery–Christ–Tao (BCCT) scaling and subspace
conditions hold:
$$\sum_i c_i \dim F_i = \dim E, \qquad
  \forall V \le E,\quad \dim V \le \sum_i c_i \dim(B_i V).$$

## Main statements

* `ConvexGeom.brascampLiebGaussianConst_lt_top_iff`: BCCT (2008) finiteness characterization.
* `ConvexGeom.brascamp_lieb`: the general higher-rank Brascamp–Lieb inequality whenever
  `brascampLiebGaussianConst B c < ⊤`.
* `ConvexGeom.brascamp_lieb_of_surjective`: the general higher-rank Brascamp–Lieb inequality for
  arbitrary surjective `B i`, valid whether `brascampLiebGaussianConst B c` is finite or `⊤`.

## References

* [E. H. Lieb, *Gaussian kernels have only Gaussian maximizers*][lieb1990].
* [J. Bennett, A. Carbery, M. Christ, and T. Tao, *The Brascamp–Lieb inequalities: finiteness,
  structure and extremals*][bcct2008].
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology BigOperators

namespace ConvexGeom

public section

/-! ### 4. Simple Data: Flag Compactness, Maximizer Existence, and Euler–Lagrange Reduction -/

section SimpleDatum

/-- Pointwise convergence on an orthonormal basis implies operator-norm convergence. -/
private lemma tendsto_toContinuousLinearMap_of_orthonormalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    {T : ℕ → V →ₗ[ℝ] V} {L : V →ₗ[ℝ] V}
    (hT : ∀ k : κ, Tendsto (fun j => T j (b k)) atTop (𝓝 (L (b k)))) :
    Tendsto (fun j => (T j).toContinuousLinearMap) atTop (𝓝 L.toContinuousLinearMap) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ j, ‖(T j).toContinuousLinearMap - L.toContinuousLinearMap‖ ≤
      ∑ k : κ, ‖T j (b k) - L (b k)‖ := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun y => ?_
    have hy : y = ∑ k : κ, ⟪b k, y⟫ • b k := (b.sum_repr' y).symm
    have hdiff : ((T j).toContinuousLinearMap - L.toContinuousLinearMap) y =
        ∑ k : κ, ⟪b k, y⟫ • (T j (b k) - L (b k)) := by
      conv_lhs => rw [hy]
      rw [sub_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
        map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, ← smul_sub]
    rw [hdiff]
    calc
      ‖∑ k : κ, ⟪b k, y⟫ • (T j (b k) - L (b k))‖
          ≤ ∑ k : κ, ‖⟪b k, y⟫ • (T j (b k) - L (b k))‖ := norm_sum_le _ _
      _ = ∑ k : κ, |⟪b k, y⟫| * ‖T j (b k) - L (b k)‖ := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k : κ, ‖y‖ * ‖T j (b k) - L (b k)‖ := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hcs := abs_real_inner_le_norm (b k) y
            rwa [b.orthonormal.1 k, one_mul] at hcs
      _ = (∑ k : κ, ‖T j (b k) - L (b k)‖) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
  have hsum_zero : Tendsto (fun j => ∑ k : κ, ‖T j (b k) - L (b k)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ∑ k : κ, ‖T j (b k) - L (b k)‖) atTop (𝓝 (∑ _k : κ, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_iff_norm_sub_tendsto_zero.mp (hT k)
    simpa using h1
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hsum_zero

/-- Operator norm of a positive-definite endomorphism is bounded by its trace. -/
private lemma opNorm_le_trace_of_isPosDef
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : V →ₗ[ℝ] V} (hP : IsPosDef P) :
    ‖P.toContinuousLinearMap‖ ≤ LinearMap.trace ℝ V P := by
  have hPsym : P.IsSymmetric := hP.isSymmetric
  let b := hPsym.eigenvectorBasis rfl
  have htr_nn : 0 ≤ LinearMap.trace ℝ V P := by
    rw [isSymmetric_trace_eq_sum_eigenvalues hPsym]
    exact Finset.sum_nonneg fun k _ => (hP.eigenvalues_pos k).le
  refine ContinuousLinearMap.opNorm_le_bound _ htr_nn fun y => ?_
  have hlam_le : ∀ k, hPsym.eigenvalues rfl k ≤ LinearMap.trace ℝ V P := fun k => by
    rw [isSymmetric_trace_eq_sum_eigenvalues hPsym]
    exact Finset.single_le_sum (fun j _ => (hP.eigenvalues_pos j).le) (Finset.mem_univ k)
  have hsq : ‖P y‖ ^ 2 ≤ (LinearMap.trace ℝ V P * ‖y‖) ^ 2 := by
    have hPy : ‖P y‖ ^ 2 = ∑ k, (hPsym.eigenvalues rfl k) ^ 2 * ⟪y, b k⟫ ^ 2 := by
      rw [← b.sum_sq_inner_right (P y)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm (P y) (b k), hPsym y (b k),
        show P (b k) = hPsym.eigenvalues rfl k • b k from hPsym.apply_eigenvectorBasis rfl k,
        inner_smul_right, mul_pow]
    have hy_sq : ∑ k, ⟪y, b k⟫ ^ 2 = ‖y‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right y
    rw [hPy, mul_pow, ← hy_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hP.eigenvalues_pos k).le (hlam_le k) 2
  have hle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htr_nn (norm_nonneg y))).mp hsq
  exact hle

/-- Uniform operator-norm bound on `(A i)` when every `B i` is surjective and
`trace (∑ i, c i • (B_i^* A_i B_i)) = 1`. -/
private lemma exists_opNorm_bound_of_surjective_trace_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hsurj : ∀ i, Function.Surjective (B i)) :
    ∃ R : ι → ℝ, (∀ i, 0 ≤ R i) ∧
      ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) →
        LinearMap.trace ℝ E (brascampLiebDatumOp B c A) = 1 →
        ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ R i := by
  have hex_delta : ∀ i, ∃ δ > 0, ∀ y : F i, δ * ‖y‖ ^ 2 ≤ ‖LinearMap.adjoint (B i) y‖ ^ 2 :=
    fun i => by
      let S : F i →ₗ[ℝ] F i := B i ∘ₗ LinearMap.adjoint (B i)
      have hS_posDef : IsPosDef S := by
        refine ⟨fun y z => ?_, fun y hy => ?_⟩
        · simp only [S, LinearMap.comp_apply]
          rw [← LinearMap.adjoint_inner_right (B i), LinearMap.adjoint_inner_left (B i)]
        · simp only [S, LinearMap.comp_apply]
          rw [← LinearMap.adjoint_inner_right (B i), real_inner_self_eq_norm_sq]
          refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hy ?_)
          obtain ⟨x, hx⟩ := hsurj i y
          have hinner : ⟪y, y⟫ = 0 := by
            calc
              ⟪y, y⟫ = ⟪B i x, y⟫ := by rw [hx]
              _ = ⟪x, LinearMap.adjoint (B i) y⟫ := (LinearMap.adjoint_inner_right (B i) x y).symm
              _ = 0 := by rw [h0, inner_zero_right]
          exact inner_self_eq_zero.mp hinner
      by_cases hdim : Module.finrank ℝ (F i) = 0
      · refine ⟨1, zero_lt_one, fun y => ?_⟩
        have : Subsingleton (F i) := Module.finrank_zero_iff.mp hdim
        simp [Subsingleton.elim y 0]
      · have hd_pos : 0 < Module.finrank ℝ (F i) := Nat.pos_of_ne_zero hdim
        let klast : Fin (Module.finrank ℝ (F i)) := ⟨Module.finrank ℝ (F i) - 1, by omega⟩
        have hSsym : S.IsSymmetric := hS_posDef.isSymmetric
        refine ⟨hSsym.eigenvalues rfl klast, hS_posDef.eigenvalues_pos klast, fun y => ?_⟩
        let b := hSsym.eigenvectorBasis rfl
        have hS_inner : ⟪S y, y⟫ = ‖LinearMap.adjoint (B i) y‖ ^ 2 := by
          simp only [S, LinearMap.comp_apply]
          rw [← LinearMap.adjoint_inner_right (B i), real_inner_self_eq_norm_sq]
        have hSy : ⟪S y, y⟫ = ∑ k, hSsym.eigenvalues rfl k * ⟪y, b k⟫ ^ 2 := by
          have hy_repr : y = ∑ k, ⟪b k, y⟫ • b k := (b.sum_repr' y).symm
          have hS_eq : S y = ∑ k, (hSsym.eigenvalues rfl k * ⟪y, b k⟫) • b k := by
            conv_lhs => rw [hy_repr]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, show S (b k) = hSsym.eigenvalues rfl k • b k from
              hSsym.apply_eigenvectorBasis rfl k, smul_smul, real_inner_comm, mul_comm]
          rw [hS_eq, sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b k) y]; ring
        have hy_sq : ∑ k, ⟪y, b k⟫ ^ 2 = ‖y‖ ^ 2 := by
          simpa [real_inner_comm] using b.sum_sq_inner_right y
        rw [← hS_inner, hSy, ← hy_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact hSsym.eigenvalues_antitone rfl (Fin.le_def.mpr (by dsimp [klast]; omega))
  choose δ hδ_pos hδ using hex_delta
  refine ⟨fun i => (c i * δ i)⁻¹, fun i => inv_nonneg.mpr (mul_nonneg (hc i).le (hδ_pos i).le),
    fun A hA htr i => ?_⟩
  have htr_term : ∀ j, δ j * LinearMap.trace ℝ (F j) (A j) ≤
      LinearMap.trace ℝ E (LinearMap.adjoint (B j) ∘ₗ A j ∘ₗ B j) := fun j => by
    rw [LinearMap.trace_comp_comm' (A j ∘ₗ B j) (LinearMap.adjoint (B j)), LinearMap.comp_assoc]
    have hAsym : (A j).IsSymmetric := (hA j).isSymmetric
    let b := hAsym.eigenvectorBasis rfl
    rw [isSymmetric_trace_eq_sum_eigenvalues hAsym, Finset.mul_sum,
      LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm, LinearMap.comp_apply, LinearMap.comp_apply, hAsym]
    rw [show A j (b k) = hAsym.eigenvalues rfl k • b k from hAsym.apply_eigenvectorBasis rfl k,
      inner_smul_right, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hbk := hδ j (b k)
    rw [b.orthonormal.1 k, one_pow, mul_one] at hbk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hbk ((hA j).eigenvalues_pos k).le
  have htr_nn : ∀ j, 0 ≤ LinearMap.trace ℝ (F j) (A j) := fun j => by
    rw [isSymmetric_trace_eq_sum_eigenvalues (hA j).isSymmetric]
    exact Finset.sum_nonneg fun k _ => ((hA j).eigenvalues_pos k).le
  have hsum_ge : c i * (δ i * LinearMap.trace ℝ (F i) (A i)) ≤ 1 := by
    rw [← htr]
    unfold brascampLiebDatumOp
    rw [map_sum]
    have hle_sum : c i * LinearMap.trace ℝ E (LinearMap.adjoint (B i) ∘ₗ A i ∘ₗ B i) ≤
        ∑ j, LinearMap.trace ℝ E (c j • (LinearMap.adjoint (B j) ∘ₗ A j ∘ₗ B j)) := by
      simp_rw [map_smul, smul_eq_mul]
      exact Finset.single_le_sum (f := fun j => c j *
          LinearMap.trace ℝ E (LinearMap.adjoint (B j) ∘ₗ A j ∘ₗ B j))
        (fun j _ => mul_nonneg (hc j).le
          ((mul_nonneg (hδ_pos j).le (htr_nn j)).trans (htr_term j)))
        (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left (htr_term i) (hc i).le).trans hle_sum
  have htr_le : LinearMap.trace ℝ (F i) (A i) ≤ (c i * δ i)⁻¹ := by
    rw [← mul_assoc] at hsum_ge
    have h1 := (le_inv_mul_iff₀ (mul_pos (hc i) (hδ_pos i))).mpr hsum_ge
    rwa [mul_one] at h1
  exact (opNorm_le_trace_of_isPosDef (hA i)).trans htr_le

/-- Given a nested flag of subspaces `⊥ = W 0 ≤ W 1 ≤ ... ≤ W m = ⊤` in a finite-dimensional real
inner product space `V`, construct an orthonormal basis `b` adapted to the flag so that each basis
vector `b α` lies in `W (lvl α).succ` and the number of basis vectors at level `p` equals
`finrank (W p.succ) - finrank (W p.castSucc)`. -/
private lemma exists_flag_adapted_orthonormalBasis.{u} :
    ∀ {m : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Fin (m + 1) → Submodule ℝ V),
      Monotone W → W 0 = ⊥ → W (Fin.last m) = ⊤ →
      ∃ (κ : Type) (_ : Fintype κ) (b : OrthonormalBasis κ ℝ V) (lvl : κ → Fin m),
        (∀ α, b α ∈ W (lvl α).succ) ∧
        (∀ p : Fin m, (Finset.univ.filter (fun α => lvl α = p)).card =
          Module.finrank ℝ (W p.succ) - Module.finrank ℝ (W p.castSucc)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ W _ hbot htop
    have hdim0 : Module.finrank ℝ V = 0 := by
      have h : (⊤ : Submodule ℝ V) = ⊥ := htop.symm.trans hbot
      rw [← finrank_top (R := ℝ) (M := V), h, finrank_bot]
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim0
    have hon : Orthonormal ℝ (Fin.elim0 : Fin 0 → V) :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → V)) := fun x _ => by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    exact ⟨Fin 0, inferInstance, OrthonormalBasis.mk hon hsp, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun p => Fin.elim0 p⟩
  | succ m ih =>
    intro V _ _ _ W hmono hbot htop
    let U : Submodule ℝ V := W (Fin.last m).castSucc
    let W' : Fin (m + 1) → Submodule ℝ U := fun p => (W p.castSucc).comap U.subtype
    have hW'_mono : Monotone W' := fun p q hpq x hx =>
      hmono (Fin.castSucc_le_castSucc_iff.mpr hpq) hx
    have hW'_bot : W' 0 = ⊥ := by
      ext ⟨x, hx⟩
      simp [W', hbot]
    have hW'_top : W' (Fin.last m) = ⊤ := by
      ext ⟨x, hx⟩
      simp [W', U]
    have hW'_finrank : ∀ p : Fin (m + 1),
        Module.finrank ℝ (W' p) = Module.finrank ℝ (W p.castSucc) :=
      fun p => by
        have hle : W p.castSucc ≤ U := hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last p))
        have hmap : (W' p).map U.subtype = W p.castSucc := by
          ext x
          simp only [Submodule.mem_map, W', Submodule.mem_comap, Submodule.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
        rw [← hmap]
        exact LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (W' p))
    obtain ⟨κ₁, inst₁, b₁, lvl₁, hmem₁, hcard₁⟩ := ih W' hW'_mono hW'_bot hW'_top
    let b₂ := stdOrthonormalBasis ℝ Uᗮ
    let κ := κ₁ ⊕ Fin (Module.finrank ℝ Uᗮ)
    let v : κ → V := Sum.elim (fun α => (b₁ α : V)) (fun β => (b₂ β : V))
    have hon : Orthonormal ℝ v := by
      refine ⟨fun k => ?_, fun k₁ k₂ hne => ?_⟩
      · cases k with
        | inl α => exact b₁.orthonormal.1 α
        | inr β => exact b₂.orthonormal.1 β
      · cases k₁ with
        | inl α₁ =>
          cases k₂ with
          | inl α₂ =>
            have hne' : α₁ ≠ α₂ := fun h => hne (congrArg Sum.inl h)
            exact b₁.orthonormal.2 hne'
          | inr β₂ =>
            exact Submodule.inner_right_of_mem_orthogonal (b₁ α₁).2 (b₂ β₂).2
        | inr β₁ =>
          cases k₂ with
          | inl α₂ =>
            rw [real_inner_comm]
            exact Submodule.inner_right_of_mem_orthogonal (b₁ α₂).2 (b₂ β₁).2
          | inr β₂ =>
            have hne' : β₁ ≠ β₂ := fun h => hne (congrArg Sum.inr h)
            exact b₂.orthonormal.2 hne'
    have hcard_eq : Fintype.card κ = Module.finrank ℝ V := by
      rw [Fintype.card_sum, ← Module.finrank_eq_card_basis b₁.toBasis, Fintype.card_fin,
        Submodule.finrank_add_finrank_orthogonal U]
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      by_cases hκ : IsEmpty κ
      · have hdim0 : Module.finrank ℝ V = 0 := by
          rw [← hcard_eq, Fintype.card_eq_zero]
        have : Subsingleton V := Module.finrank_zero_iff.mp hdim0
        intro x _
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _
      · have : Nonempty κ := not_isEmpty_iff.mp hκ
        let hB := basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent hcard_eq
        have hcoe : (hB : κ → V) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
        rw [← hcoe, hB.span_eq]
    let b : OrthonormalBasis κ ℝ V := OrthonormalBasis.mk hon hsp
    let lvl : κ → Fin (m + 1) := Sum.elim (fun α => (lvl₁ α).castSucc) (fun _ => Fin.last m)
    refine ⟨κ, inferInstance, b, lvl, ?_, ?_⟩
    · intro k
      cases k with
      | inl α =>
        have hcoe : b (Sum.inl α) = (b₁ α : V) := by simp [b, v]
        rw [hcoe]
        exact hmem₁ α
      | inr β =>
        have hlast : (lvl (Sum.inr β)).succ = Fin.last (m + 1) := rfl
        rw [hlast, htop]; trivial
    · intro p
      classical
      cases p using Fin.lastCases with
      | last =>
        have hfilt : Finset.univ.filter (fun k : κ => lvl k = Fin.last m) =
            Finset.univ.image Sum.inr := by
          ext k
          cases k with
          | inl α =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              reduceCtorEq, and_false, exists_false, iff_false]
            exact (Fin.castSucc_lt_last (lvl₁ α)).ne
          | inr β =>
            simp [lvl]
        rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_fin]
        have htop_dim : Module.finrank ℝ (W (Fin.last m).succ) = Module.finrank ℝ V := by
          have : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [this, htop, finrank_top]
        have hadd := Submodule.finrank_add_finrank_orthogonal U
        rw [htop_dim]
        change Module.finrank ℝ Uᗮ = Module.finrank ℝ V - Module.finrank ℝ U
        omega
      | cast p' =>
        have hfilt : Finset.univ.filter (fun k : κ => lvl k = p'.castSucc) =
            (Finset.univ.filter (fun α : κ₁ => lvl₁ α = p')).image Sum.inl := by
          ext k
          cases k with
          | inl α =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              lvl, Sum.elim_inl, Fin.castSucc_inj]
            exact ⟨fun h => ⟨α, h, rfl⟩, fun ⟨a, ha, hEq⟩ => Sum.inl.inj hEq ▸ ha⟩
          | inr β =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              reduceCtorEq, and_false, exists_false, iff_false]
            exact (Fin.castSucc_lt_last p').ne'
        rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, hcard₁ p',
          hW'_finrank p'.succ, hW'_finrank p'.castSucc]
        rfl

/-- Abel summation in the exponent for a telescoping product of block scales. -/
private lemma prod_rpow_sub_eq_prod_div_rpow {m' : ℕ}
    {σ : Fin (m' + 1) → ℝ} (hσ : ∀ p, 0 < σ p)
    {s : Fin (m' + 2) → ℝ} (hs0 : s 0 = 0) (hs_last : s (Fin.last (m' + 1)) = 0) :
    ∏ p : Fin (m' + 1), σ p ^ (s p.succ - s p.castSucc) =
      ∏ q : Fin m', (σ q.castSucc / σ q.succ) ^ (s q.castSucc.succ) := by
  have hlhs_pos : 0 < ∏ p : Fin (m' + 1), σ p ^ (s p.succ - s p.castSucc) :=
    Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (hσ p) _
  have hrhs_pos : 0 < ∏ q : Fin m', (σ q.castSucc / σ q.succ) ^ (s q.castSucc.succ) :=
    Finset.prod_pos fun q _ => Real.rpow_pos_of_pos (div_pos (hσ _) (hσ _)) _
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
  congr 1
  rw [Real.log_prod (fun p _ => (Real.rpow_pos_of_pos (hσ p) _).ne'),
    Real.log_prod (fun q _ => (Real.rpow_pos_of_pos (div_pos (hσ _) (hσ _)) _).ne')]
  have h1 : ∀ p : Fin (m' + 1),
      Real.log (σ p ^ (s p.succ - s p.castSucc)) =
        s p.succ * Real.log (σ p) - s p.castSucc * Real.log (σ p) := fun p => by
    rw [Real.log_rpow (hσ p)]; ring
  have h2 : ∀ q : Fin m',
      Real.log ((σ q.castSucc / σ q.succ) ^ (s q.castSucc.succ)) =
        s q.castSucc.succ * Real.log (σ q.castSucc) - s q.castSucc.succ * Real.log (σ q.succ) :=
    fun q => by
      rw [Real.log_rpow (div_pos (hσ _) (hσ _)), Real.log_div (hσ _).ne' (hσ _).ne']; ring
  simp_rw [h1, h2, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun p : Fin (m' + 1) => s p.succ * Real.log (σ p)),
    Fin.sum_univ_succ (f := fun p : Fin (m' + 1) => s p.castSucc * Real.log (σ p))]
  have hlast_eq : (Fin.last m').succ = Fin.last (m' + 1) := rfl
  have hzero_eq : (0 : Fin (m' + 1)).castSucc = (0 : Fin (m' + 2)) := rfl
  rw [hlast_eq, hs_last, zero_mul, add_zero, hzero_eq, hs0, zero_mul, zero_add]
  congr 1

/-- Hadamard determinant upper bound along an adapted orthonormal flag basis. -/
private lemma flag_case2_detA_upper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hsurj : ∀ i, Function.Surjective (B i))
    {A : ℕ → ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ k i, IsPosDef (A k i))
    {m' : ℕ} {σ : ℕ → Fin (m' + 1) → ℝ} (hσ_pos : ∀ k p, 0 < σ k p)
    {V : Fin (m' + 2) → Submodule ℝ E} (hV_mono : Monotone V)
    (hV_bot : V 0 = ⊥) (hV_top : V (Fin.last (m' + 1)) = ⊤)
    {U : ℕ → E →ₗ[ℝ] E} (hU_tend : ∀ v : E, Tendsto (fun k => U k v) atTop (𝓝 v))
    (hU_quad : ∀ (k : ℕ) (p : Fin (m' + 1)) (v : E), v ∈ V p.succ →
      ⟪brascampLiebDatumOp B c (A k) (U k v), U k v⟫ ≤ σ k p * ‖v‖ ^ 2)
    (i : ι) :
    ∃ C_i > 0, ∀ᶠ k in atTop,
      LinearMap.det (A k i) ≤ C_i * ∏ p : Fin (m' + 1),
        (σ k p) ^ (Module.finrank ℝ ((V p.succ).map (B i)) -
          Module.finrank ℝ ((V p.castSucc).map (B i))) := by
  classical
  let Wi : Fin (m' + 2) → Submodule ℝ (F i) := fun p => (V p).map (B i)
  have hWi_mono : Monotone Wi := fun p q hpq => Submodule.map_mono (hV_mono hpq)
  have hWi_bot : Wi 0 = ⊥ := by simp [Wi, hV_bot]
  have hWi_top : Wi (Fin.last (m' + 1)) = ⊤ := by
    dsimp only [Wi]
    rw [hV_top, Submodule.map_top, LinearMap.range_eq_top.mpr (hsurj i)]
  obtain ⟨κi, _, fi, lvli, hmemi, hcardi⟩ :=
    exists_flag_adapted_orthonormalBasis Wi hWi_mono hWi_bot hWi_top
  have hex_v : ∀ α : κi, ∃ v : E, v ∈ V (lvli α).succ ∧ B i v = fi α := fun α =>
    Submodule.mem_map.mp (hmemi α)
  choose vi hvi_mem hvi_eq using hex_v
  let Ti : ℕ → F i →ₗ[ℝ] F i := fun k => fi.toBasis.constr ℝ (fun α => B i (U k (vi α)))
  have hTi_apply : ∀ k α, Ti k (fi α) = B i (U k (vi α)) := fun k α => by
    simp [Ti]
  have hTi_tend : Tendsto (fun k => (Ti k).toContinuousLinearMap) atTop
      (𝓝 (LinearMap.id : F i →ₗ[ℝ] F i).toContinuousLinearMap) := by
    refine tendsto_toContinuousLinearMap_of_orthonormalBasis fi fun α => ?_
    simp_rw [hTi_apply, LinearMap.id_apply, ← hvi_eq α]
    exact ((B i).continuous_of_finiteDimensional.tendsto (vi α)).comp (hU_tend (vi α))
  have hdetTi_tend : Tendsto (fun k => LinearMap.det (Ti k)) atTop (𝓝 1) := by
    have h1 := (continuous_det_clm.tendsto
      (LinearMap.id : F i →ₗ[ℝ] F i).toContinuousLinearMap).comp hTi_tend
    have hdet1 : LinearMap.det
        ((LinearMap.id : F i →ₗ[ℝ] F i).toContinuousLinearMap : F i →ₗ[ℝ] F i) = 1 :=
      LinearMap.det_id
    rw [hdet1] at h1
    exact h1
  have hev_detTi : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ LinearMap.det (Ti k) := by
    filter_upwards [hdetTi_tend (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    exact le_of_lt hk
  set C_i : ℝ := 4 * ∏ α : κi, (c i)⁻¹ * (‖vi α‖ ^ 2 + 1)
  have hCi_pos : 0 < C_i :=
    mul_pos (by norm_num) (Finset.prod_pos fun α _ =>
      mul_pos (inv_pos.mpr (hc i)) (by positivity))
  refine ⟨C_i, hCi_pos, ?_⟩
  filter_upwards [hev_detTi] with k hdet_ge
  have hdet_ne : LinearMap.det (Ti k) ≠ 0 := by linarith
  let P : F i →ₗ[ℝ] F i := LinearMap.adjoint (Ti k) ∘ₗ A k i ∘ₗ Ti k
  have hP_posDef : IsPosDef P := (hA k i).conj_adjoint hdet_ne
  have hdetP_eq : LinearMap.det P = (LinearMap.det (Ti k)) ^ 2 * LinearMap.det (A k i) := by
    simp only [P, LinearMap.det_comp, det_adjoint_eq_det]; ring
  have hhad := hP_posDef.det_le_prod_inner fi
  have hdiag_le : ∀ α : κi, ⟪P (fi α), fi α⟫ ≤
      ((c i)⁻¹ * (‖vi α‖ ^ 2 + 1)) * σ k (lvli α) := fun α => by
    have h1 : ⟪P (fi α), fi α⟫ = ⟪A k i (B i (U k (vi α))), B i (U k (vi α))⟫ := by
      simp only [P, LinearMap.comp_apply, LinearMap.adjoint_inner_left, hTi_apply]
    have h2 : c i * ⟪A k i (B i (U k (vi α))), B i (U k (vi α))⟫ ≤
        ⟪brascampLiebDatumOp B c (A k) (U k (vi α)), U k (vi α)⟫ := by
      rw [inner_brascampLiebDatumOp]
      exact Finset.single_le_sum
        (f := fun j => c j * ⟪A k j (B j (U k (vi α))), B j (U k (vi α))⟫)
        (fun j _ => mul_nonneg (hc j).le ((hA k j).inner_nonneg _)) (Finset.mem_univ i)
    have h3 : ⟪A k i (B i (U k (vi α))), B i (U k (vi α))⟫ ≤
        (c i)⁻¹ * ⟪brascampLiebDatumOp B c (A k) (U k (vi α)), U k (vi α)⟫ :=
      (le_inv_mul_iff₀ (hc i)).mpr h2
    have h4 := hU_quad k (lvli α) (vi α) (hvi_mem α)
    rw [h1]
    calc
      ⟪A k i (B i (U k (vi α))), B i (U k (vi α))⟫
          ≤ (c i)⁻¹ * (σ k (lvli α) * ‖vi α‖ ^ 2) :=
            h3.trans (mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (hc i).le))
      _ ≤ ((c i)⁻¹ * (‖vi α‖ ^ 2 + 1)) * σ k (lvli α) := by
            have hle1 : ‖vi α‖ ^ 2 ≤ ‖vi α‖ ^ 2 + 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (hc i).le)) (hσ_pos k (lvli α)).le
            exact le_trans (le_of_eq (by ring)) hmul
  have hprod_le : ∏ α : κi, ⟪P (fi α), fi α⟫ ≤
      (∏ α : κi, (c i)⁻¹ * (‖vi α‖ ^ 2 + 1)) *
        ∏ p : Fin (m' + 1), (σ k p) ^ (Module.finrank ℝ (Wi p.succ) -
          Module.finrank ℝ (Wi p.castSucc)) := by
    have hgroup : ∏ α : κi, σ k (lvli α) =
        ∏ p : Fin (m' + 1), (σ k p) ^ (Module.finrank ℝ (Wi p.succ) -
          Module.finrank ℝ (Wi p.castSucc)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := lvli)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Finset.prod_congr rfl (fun α hα => by rw [(Finset.mem_filter.mp hα).2]),
        Finset.prod_const, hcardi p]
    rw [← hgroup, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun α _ => hP_posDef.inner_nonneg _) fun α _ => hdiag_le α
  have hdet_sq : (1 / 4 : ℝ) ≤ (LinearMap.det (Ti k)) ^ 2 := by nlinarith
  have hbound1 : (1 / 4 : ℝ) * LinearMap.det (A k i) ≤
      (∏ α : κi, (c i)⁻¹ * (‖vi α‖ ^ 2 + 1)) *
        ∏ p : Fin (m' + 1), (σ k p) ^ (Module.finrank ℝ (Wi p.succ) -
          Module.finrank ℝ (Wi p.castSucc)) :=
    (mul_le_mul_of_nonneg_right hdet_sq (hA k i).det_pos.le).trans
      (hdetP_eq ▸ hhad.trans hprod_le)
  dsimp only [C_i]
  linarith

/-- Degenerate-ratio case (Case 2) of the Flag Compactness Lemma: when some consecutive
eigenvalue ratio `r_lim a = 0`, the strict subspace inequality forces the Gaussian ratio `D`
to tend to `0` along the subsequence. -/
private lemma flag_case2_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hn : 0 < Module.finrank ℝ E)
    (hscale : ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ))
    (hsurj : ∀ i, Function.Surjective (B i))
    (hstrict : ∀ V : Submodule ℝ E, 0 < Module.finrank ℝ V →
      Module.finrank ℝ V < Module.finrank ℝ E →
      (Module.finrank ℝ V : ℝ) < ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ))
    {A : ℕ → ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ k i, IsPosDef (A k i))
    (hM : ∀ k, IsPosDef (brascampLiebDatumOp B c (A k)))
    {e_lim : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    (he_tend : ∀ a : Fin (Module.finrank ℝ E),
      Tendsto (fun k => (hM k).1.eigenvectorBasis rfl a.rev) atTop (𝓝 (e_lim a)))
    {r_lim : Fin (Module.finrank ℝ E - 1) → ℝ}
    (hr_tend : ∀ a : Fin (Module.finrank ℝ E - 1),
      Tendsto (fun k =>
        (hM k).1.eigenvalues rfl (⟨a.val, by omega⟩ : Fin (Module.finrank ℝ E)).rev /
        (hM k).1.eigenvalues rfl (⟨a.val + 1, by omega⟩ : Fin (Module.finrank ℝ E)).rev)
        atTop (𝓝 (r_lim a)))
    (hr_nn : ∀ a, 0 ≤ r_lim a)
    (hdeg : ∃ a : Fin (Module.finrank ℝ E - 1), r_lim a = 0) :
    Tendsto (fun k => (∏ i, (LinearMap.det (A k i)) ^ c i) /
      LinearMap.det (brascampLiebDatumOp B c (A k))) atTop (𝓝 0) := by
  classical
  let n := Module.finrank ℝ E
  let μ : ℕ → Fin n → ℝ := fun k a => (hM k).isSymmetric.eigenvalues rfl a.rev
  have hμ_pos : ∀ k a, 0 < μ k a := fun k a => (hM k).eigenvalues_pos a.rev
  have hμ_mono : ∀ k, Monotone (μ k) := fun k a b hab =>
    (hM k).isSymmetric.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hab)
  let e : ℕ → Fin n → E := fun k a => (hM k).isSymmetric.eigenvectorBasis rfl a.rev
  -- Partition `0 = κ 0 < κ 1 < ... < κ (m' + 1) = n` at all vanishing ratio positions.
  let S : Finset (Fin (n - 1)) := Finset.univ.filter (fun a => r_lim a = 0)
  obtain ⟨a₀, ha₀⟩ := hdeg
  have ha₀_mem : a₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩
  let T : Finset ℕ := ({0, n} : Finset ℕ) ∪ S.image (fun a => a.val + 1)
  have h0_mem : 0 ∈ T := Finset.mem_union_left _ (by simp)
  have hn_mem : n ∈ T := Finset.mem_union_left _ (by simp)
  have ha₀_T : a₀.val + 1 ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a₀, ha₀_mem, rfl⟩)
  have hT_card_ge : 3 ≤ T.card := by
    have hsub : ({0, a₀.val + 1, n} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0_mem
      · exact ha₀_T
      · exact hn_mem
    have hcard3 : ({0, a₀.val + 1, n} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    exact hcard3 ▸ Finset.card_le_card hsub
  obtain ⟨m', hm'_card⟩ : ∃ m', T.card = m' + 2 := ⟨T.card - 2, by omega⟩
  have hm'_pos : 0 < m' := by omega
  let κ : Fin (m' + 2) ↪o ℕ := T.orderEmbOfFin hm'_card
  have hT_le_n : ∀ x ∈ T, x ≤ n := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> omega
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      omega
  have hκ_zero : κ 0 = 0 := by
    have h1 := Finset.orderEmbOfFin_zero hm'_card (by omega)
    exact le_antisymm (h1 ▸ Finset.min'_le T 0 h0_mem) (Nat.zero_le _)
  have hκ_last : κ (Fin.last (m' + 1)) = n := by
    have h1 := Finset.orderEmbOfFin_last hm'_card (by omega)
    exact le_antisymm (hT_le_n _ (Finset.orderEmbOfFin_mem T hm'_card _))
      (h1 ▸ Finset.le_max' T n hn_mem)
  have hκ_le_n : ∀ p : Fin (m' + 2), κ p ≤ n := fun p =>
    hT_le_n _ (Finset.orderEmbOfFin_mem T hm'_card p)
  have hκ_strict : StrictMono κ := κ.strictMono
  -- Block scales `σ k p = μ k (κ p.succ - 1)` (the largest eigenvalue in block `p`).
  have hκ_succ_pos : ∀ p : Fin (m' + 1), 0 < κ p.succ := fun p =>
    lt_of_le_of_lt (Nat.zero_le _) (hκ_zero ▸ hκ_strict (Fin.succ_pos p))
  let σ : ℕ → Fin (m' + 1) → ℝ := fun k p => μ k ⟨κ p.succ - 1, by have := hκ_le_n p.succ; omega⟩
  have hσ_pos : ∀ k p, 0 < σ k p := fun k p => hμ_pos k _
  -- Step A: within each block `p`, every eigenvalue `μ k a` satisfies `c_p * σ k p ≤ μ k a ≤ σ k p`
  -- eventually, giving `C_low * ∏ p, (σ k p)^(κ p.succ - κ p.castSucc) ≤ det M(k)` eventually.
  have hratio_within : ∀ (p : Fin (m' + 1)) (a : Fin n),
      κ p.castSucc ≤ a.val → a.val < κ p.succ →
      ∃ L > 0, Tendsto (fun k => μ k a / σ k p) atTop (𝓝 L) := by
    intro p a hlo hhi
    -- Induction on `d = (κ p.succ - 1) - a.val`.
    suffices haux : ∀ d : ℕ, ∀ (a : Fin n),
        κ p.castSucc ≤ a.val → a.val + d = κ p.succ - 1 →
        ∃ L > 0, Tendsto (fun k => μ k a / σ k p) atTop (𝓝 L) by
      exact haux ((κ p.succ - 1) - a.val) a hlo (by omega)
    intro d
    induction d with
    | zero =>
      intro a _ ha_eq
      refine ⟨1, zero_lt_one, ?_⟩
      have ha_idx : a = ⟨κ p.succ - 1, by have := hκ_le_n p.succ; omega⟩ :=
        Fin.ext (by omega)
      simp_rw [ha_idx, σ, div_self (hμ_pos _ _).ne']
      exact tendsto_const_nhds
    | succ d ih =>
      intro a hlo ha_eq
      have ha1_lt : a.val + 1 < n := by have := hκ_le_n p.succ; omega
      let a' : Fin n := ⟨a.val + 1, ha1_lt⟩
      obtain ⟨L', hL'_pos, hL'_tend⟩ :=
        ih a' (by dsimp only [a']; omega) (by dsimp only [a']; omega)
      let b_idx : Fin (n - 1) := ⟨a.val, by omega⟩
      have hb_pos : 0 < r_lim b_idx := by
        rcases (hr_nn b_idx).eq_or_lt with h0 | hpos
        · exfalso
          have hmemT : a.val + 1 ∈ T := Finset.mem_union_right _
            (Finset.mem_image.mpr
              ⟨b_idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.symm⟩, rfl⟩)
          have hmemR : a.val + 1 ∈ Set.range κ := by
            rwa [Finset.range_orderEmbOfFin]
          obtain ⟨q, hq⟩ := hmemR
          have hq_gt : p.castSucc < q := hκ_strict.lt_iff_lt.mp (by omega)
          have hq_lt : q < p.succ := hκ_strict.lt_iff_lt.mp (by omega)
          have : p.val < q.val := hq_gt
          have : q.val < p.val + 1 := hq_lt
          omega
        · exact hpos
      refine ⟨r_lim b_idx * L', mul_pos hb_pos hL'_pos, ?_⟩
      have hprod := (hr_tend b_idx).mul hL'_tend
      refine hprod.congr fun k => ?_
      have hne : μ k a' ≠ 0 := (hμ_pos k a').ne'
      change (μ k a / μ k a') * (μ k a' / σ k p) = μ k a / σ k p
      field_simp [hne]
  have hdetM_lower : ∃ C_low > 0, ∀ᶠ k in atTop,
      C_low * ∏ p : Fin (m' + 1), (σ k p) ^ (κ p.succ - κ p.castSucc) ≤
        LinearMap.det (brascampLiebDatumOp B c (A k)) := by
    -- Map each `a : Fin n` to its unique block `blk a` with `κ (blk a) ≤ a < κ (blk a).succ`.
    have hex_blk : ∀ a : Fin n, ∃ p : Fin (m' + 1), κ p.castSucc ≤ a.val ∧ a.val < κ p.succ := by
      intro a
      let s := Finset.univ.filter (fun q : Fin (m' + 2) => κ q ≤ a.val)
      have hs_ne : s.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hκ_zero]; omega⟩⟩
      let q := s.max' hs_ne
      have hq_le : κ q ≤ a.val := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
      have hq_lt_last : q < Fin.last (m' + 1) := by
        by_contra hge
        have hq_eq : q = Fin.last (m' + 1) := le_antisymm (Fin.le_last q) (not_lt.mp hge)
        rw [hq_eq, hκ_last] at hq_le; omega
      let p : Fin (m' + 1) := ⟨q.val, hq_lt_last⟩
      refine ⟨p, hq_le, ?_⟩
      by_contra hge
      push Not at hge
      have hmem : p.succ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle_max := Finset.le_max' s p.succ hmem
      have : q.val + 1 ≤ q.val := hle_max
      omega
    choose blk hblk_lo hblk_hi using hex_blk
    have hex_L : ∀ a : Fin n, ∃ L > 0, Tendsto (fun k => μ k a / σ k (blk a)) atTop (𝓝 L) :=
      fun a => hratio_within (blk a) a (hblk_lo a) (hblk_hi a)
    choose La hLa_pos hLa_tend using hex_L
    refine ⟨∏ a : Fin n, (La a / 2), Finset.prod_pos fun a _ => half_pos (hLa_pos a), ?_⟩
    have hev_a : ∀ a : Fin n, ∀ᶠ k in atTop, (La a / 2) * σ k (blk a) ≤ μ k a := fun a => by
      have hmem : Ioi (La a / 2) ∈ 𝓝 (La a) := Ioi_mem_nhds (half_lt_self (hLa_pos a))
      filter_upwards [hLa_tend a hmem] with k hk
      exact (le_div_iff₀ (hσ_pos k (blk a))).mp (le_of_lt hk)
    filter_upwards [eventually_all.mpr hev_a] with k hk
    have hdet_eq : LinearMap.det (brascampLiebDatumOp B c (A k)) = ∏ a : Fin n, μ k a := by
      rw [isSymmetric_det_eq_prod_eigenvalues (hM k).isSymmetric]
      exact (Equiv.prod_comp Fin.revPerm (fun a => (hM k).isSymmetric.eigenvalues rfl a)).symm
    have hσ_group : ∏ a : Fin n, σ k (blk a) =
        ∏ p : Fin (m' + 1), (σ k p) ^ (κ p.succ - κ p.castSucc) := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := blk)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Finset.prod_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
        Finset.prod_const]
      congr 1
      have hfilt_eq : Finset.univ.filter (fun a : Fin n => blk a = p) =
          Finset.univ.filter (fun a : Fin n => κ p.castSucc ≤ a.val ∧ a.val < κ p.succ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h ▸ ⟨hblk_lo a, hblk_hi a⟩, fun ⟨hlo, hhi⟩ => ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (blk a).succ ≤ p.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
          have := hκ_strict.monotone hle
          have := hblk_hi a; omega
        · have hle : p.succ ≤ (blk a).castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
          have := hκ_strict.monotone hle
          have := hblk_lo a; omega
      rw [hfilt_eq]
      have hbij :
          (Finset.univ.filter (fun a : Fin n => κ p.castSucc ≤ a.val ∧ a.val < κ p.succ)).card =
          (Finset.Ico (κ p.castSucc) (κ p.succ)).card := by
        refine Finset.card_bij (fun a _ => a.val)
          (fun a ha => Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 (hκ_le_n p.succ)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    rw [hdet_eq, ← hσ_group, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun a _ => mul_nonneg (half_pos (hLa_pos a)).le (hσ_pos k _).le)
      fun a _ => hk a
  -- Step B: consecutive block scale ratios `σ k q.castSucc / σ k q.succ → 0`.
  have hσ_ratio_zero : ∀ q : Fin m',
      Tendsto (fun k => σ k q.castSucc / σ k q.succ) atTop (𝓝 0) := fun q => by
    have hcut_pos : 0 < κ q.castSucc.succ := hκ_succ_pos q.castSucc
    have hcut_lt : κ q.castSucc.succ < n :=
      lt_of_lt_of_le (hκ_strict (by change q.val + 1 < m' + 1; omega)) (le_of_eq hκ_last)
    have hcut_mem : κ q.castSucc.succ ∈ T := Finset.orderEmbOfFin_mem T hm'_card _
    let cutIdx : Fin (n - 1) := ⟨κ q.castSucc.succ - 1, by omega⟩
    have hcut_S : cutIdx ∈ S := by
      rcases Finset.mem_union.mp hcut_mem with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h0 | hn' <;> omega
      · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp h
        have hEq : cutIdx = b := Fin.ext (by dsimp only [cutIdx]; omega)
        rwa [hEq]
    have hr0 : r_lim cutIdx = 0 := (Finset.mem_filter.mp hcut_S).2
    have ht_zero : Tendsto (fun k =>
        μ k ⟨cutIdx.val, by omega⟩ / μ k ⟨cutIdx.val + 1, by omega⟩) atTop (𝓝 0) := by
      have ht := hr_tend cutIdx
      rwa [hr0] at ht
    refine squeeze_zero (fun k => div_nonneg (hσ_pos k _).le (hσ_pos k _).le) (fun k => ?_) ht_zero
    have hle_den : μ k ⟨cutIdx.val + 1, by omega⟩ ≤ σ k q.succ := by
      refine hμ_mono k ?_
      change (κ q.castSucc.succ - 1) + 1 ≤ κ q.succ.succ - 1
      have hlt : κ q.castSucc.succ < κ q.succ.succ :=
        hκ_strict (by change q.val + 1 < q.val + 2; omega)
      omega
    have hnum_eq : σ k q.castSucc = μ k ⟨cutIdx.val, by omega⟩ := rfl
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (hμ_pos k _).le (hμ_pos k _) hle_den
  -- Step C: construct the limit flag `V_p = span { e_lim a | a < κ p }`, `W_{i, p} = V_p.map B_i`,
  -- and bound `det (A k i)` via Hadamard's inequality along an adapted orthonormal basis.
  let V : Fin (m' + 2) → Submodule ℝ E := fun p =>
    Submodule.span ℝ (Set.range fun a : Fin (κ p) =>
      e_lim ⟨a.val, lt_of_lt_of_le a.isLt (hκ_le_n p)⟩)
  have hV_mono : Monotone V := fun p q hpq => by
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a.val, lt_of_lt_of_le a.isLt (hκ_strict.monotone hpq)⟩, rfl⟩
  have hV_bot : V 0 = ⊥ := by
    have : Set.range (fun a : Fin (κ 0) =>
        e_lim ⟨a.val, lt_of_lt_of_le a.isLt (hκ_le_n 0)⟩) = ∅ := by
      rw [Set.range_eq_empty_iff]; rw [hκ_zero]; infer_instance
    simp [V, this]
  have hV_finrank : ∀ p : Fin (m' + 2), Module.finrank ℝ (V p) = κ p := fun p => by
    have hinj : Function.Injective (fun a : Fin (κ p) =>
        (⟨a.val, lt_of_lt_of_le a.isLt (hκ_le_n p)⟩ : Fin n)) := fun a b h =>
      Fin.ext (by simpa using congrArg Fin.val h)
    have hli := (e_lim.orthonormal.comp _ hinj).linearIndependent
    simpa [V, Function.comp_def] using finrank_span_eq_card hli
  have hV_top : V (Fin.last (m' + 1)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hV_finrank, hκ_last])
  -- Orthogonal maps `U k : e_lim a ↦ e k a`.
  let U : ℕ → E →ₗ[ℝ] E := fun k =>
    e_lim.toBasis.constr ℝ (e k)
  have hU_apply : ∀ k a, U k (e_lim a) = e k a := fun k a => by
    simp [U]
  have hU_tend : ∀ v : E, Tendsto (fun k => U k v) atTop (𝓝 v) := fun v => by
    have hv : v = ∑ a : Fin n, ⟪e_lim a, v⟫ • e_lim a := (e_lim.sum_repr' v).symm
    have hU_eq : ∀ k, U k v = ∑ a : Fin n, ⟪e_lim a, v⟫ • e k a := fun k => by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, hU_apply]
    simp_rw [hU_eq]
    conv_rhs => rw [hv]
    exact tendsto_finsetSum Finset.univ fun a _ => (he_tend a).const_smul _
  have hU_quad : ∀ (k : ℕ) (p : Fin (m' + 1)) (v : E), v ∈ V p.succ →
      ⟪brascampLiebDatumOp B c (A k) (U k v), U k v⟫ ≤ σ k p * ‖v‖ ^ 2 := fun k p v hv => by
    have horth_hi : ∀ a : Fin n, κ p.succ ≤ a.val → ⟪e_lim a, v⟫ = 0 := fun a ha => by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx => by rw [inner_smul_right, hx, mul_zero]) hv
      rintro _ ⟨b, rfl⟩
      have hne : a ≠ ⟨b.val, lt_of_lt_of_le b.isLt (hκ_le_n p.succ)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact e_lim.orthonormal.2 hne
    have hv_repr : v = ∑ a : Fin n, ⟪e_lim a, v⟫ • e_lim a := (e_lim.sum_repr' v).symm
    have hUv : U k v = ∑ a : Fin n, ⟪e_lim a, v⟫ • e k a := by
      conv_lhs => rw [hv_repr]; simp [map_sum, map_smul, hU_apply]
    have hMUv : brascampLiebDatumOp B c (A k) (U k v) =
        ∑ a : Fin n, (μ k a * ⟪e_lim a, v⟫) • e k a := by
      rw [hUv, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, (hM k).isSymmetric.apply_eigenvectorBasis rfl a.rev, smul_smul, mul_comm]; rfl
    have hquad_eq : ⟪brascampLiebDatumOp B c (A k) (U k v), U k v⟫ =
        ∑ a : Fin n, μ k a * ⟪e_lim a, v⟫ ^ 2 := by
      rw [hMUv, hUv, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          ((hM k).isSymmetric.eigenvectorBasis rfl).orthonormal.1 a.rev, one_pow, mul_one]; ring
      · intro b _ hba
        have horth : ⟪e k a, e k b⟫ = 0 :=
          ((hM k).isSymmetric.eigenvectorBasis rfl).orthonormal.2
            (fun h => hba (Fin.rev_injective h.symm))
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, mul_zero]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hv_sq : ∑ a : Fin n, ⟪e_lim a, v⟫ ^ 2 = ‖v‖ ^ 2 := e_lim.sum_sq_inner_right v
    rw [hquad_eq, ← hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hlt : a.val < κ p.succ
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact hμ_mono k (Fin.le_def.mpr (by dsimp; omega))
    · have h0 := horth_hi a (by omega)
      simp [h0]
  -- Bound `det (A k i)` for each `i : ι` via Hadamard's inequality.
  have hdetA_upper : ∀ i : ι, ∃ C_i > 0, ∀ᶠ k in atTop,
      LinearMap.det (A k i) ≤ C_i * ∏ p : Fin (m' + 1),
        (σ k p) ^ (Module.finrank ℝ ((V p.succ).map (B i)) -
          Module.finrank ℝ ((V p.castSucc).map (B i))) := fun i =>
    flag_case2_detA_upper hc hsurj hA hσ_pos hV_mono hV_bot hV_top hU_tend hU_quad i
  -- Step D: combine all `i` with `hdetM_lower` and apply Abel summation.
  obtain ⟨C_low, hClow_pos, hev_low⟩ := hdetM_lower
  choose Ci hCi_pos hev_Ci using hdetA_upper
  set C_tot : ℝ := (∏ i, Ci i ^ c i) / C_low
  have hCtot_pos : 0 < C_tot :=
    div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hCi_pos i) _) hClow_pos
  let s : Fin (m' + 2) → ℝ := fun p =>
    (∑ i, c i * (Module.finrank ℝ ((V p).map (B i)) : ℝ)) - (κ p : ℝ)
  have hs0 : s 0 = 0 := by
    dsimp only [s]
    have hdim0 : ∀ i, Module.finrank ℝ ((V 0).map (B i)) = 0 := fun i => by
      rw [hV_bot, Submodule.map_bot, finrank_bot]
    simp_rw [hdim0, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
    rw [hκ_zero, Nat.cast_zero, sub_self]
  have hs_last : s (Fin.last (m' + 1)) = 0 := by
    dsimp only [s]
    have hmap : ∀ i, Module.finrank ℝ ((V (Fin.last (m' + 1))).map (B i)) =
        Module.finrank ℝ (F i) := fun i => by
      rw [hV_top, Submodule.map_top, LinearMap.range_eq_top.mpr (hsurj i), finrank_top]
    simp_rw [hmap]
    rw [hscale, hκ_last]
    exact sub_self _
  have hs_pos : ∀ q : Fin m', 0 < s q.castSucc.succ := fun q => by
    dsimp only [s]
    have h1 : 0 < Module.finrank ℝ (V q.castSucc.succ) := by
      rw [hV_finrank]; exact hκ_succ_pos q.castSucc
    have h2 : Module.finrank ℝ (V q.castSucc.succ) < Module.finrank ℝ E := by
      rw [hV_finrank]
      exact lt_of_lt_of_le (hκ_strict (by change q.val + 1 < m' + 1; omega)) (le_of_eq hκ_last)
    have hlt := hstrict (V q.castSucc.succ) h1 h2
    rw [hV_finrank] at hlt
    linarith
  have hev_upper : ∀ᶠ k in atTop,
      (∏ i, (LinearMap.det (A k i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c (A k)) ≤
        C_tot * ∏ q : Fin m', (σ k q.castSucc / σ k q.succ) ^ (s q.castSucc.succ) := by
    filter_upwards [hev_low, eventually_all.mpr hev_Ci] with k hlow hup
    have hnum_le : ∏ i, (LinearMap.det (A k i)) ^ c i ≤
        (∏ i, Ci i ^ c i) * ∏ p : Fin (m' + 1),
          (σ k p) ^ (∑ i, c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
            (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ))) := by
      have hterm : ∀ i, (LinearMap.det (A k i)) ^ c i ≤
          Ci i ^ c i * ∏ p : Fin (m' + 1),
            (σ k p) ^ (c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
              (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ))) := fun i => by
        have h1 := Real.rpow_le_rpow (hA k i).det_pos.le (hup i) (hc i).le
        rw [Real.mul_rpow (hCi_pos i).le
              (Finset.prod_nonneg fun p _ => pow_nonneg (hσ_pos k p).le _),
          finset_prod_rpow (fun p _ => pow_nonneg (hσ_pos k p).le _)] at h1
        refine h1.trans_eq ?_
        congr 1
        refine Finset.prod_congr rfl fun p _ => ?_
        have hle_dim : Module.finrank ℝ ((V p.castSucc).map (B i)) ≤
            Module.finrank ℝ ((V p.succ).map (B i)) :=
          Submodule.finrank_mono (Submodule.map_mono (hV_mono (Fin.castSucc_le_succ p)))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k p).le, Nat.cast_sub hle_dim, mul_comm]
      calc
        ∏ i, (LinearMap.det (A k i)) ^ c i
            ≤ ∏ i, (Ci i ^ c i * ∏ p : Fin (m' + 1),
                (σ k p) ^ (c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
                  (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ)))) :=
              Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (hA k i).det_pos _).le)
                fun i _ => hterm i
        _ = (∏ i, Ci i ^ c i) * ∏ p : Fin (m' + 1),
              ∏ i, (σ k p) ^ (c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
                (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ))) := by
              rw [Finset.prod_mul_distrib, Finset.prod_comm]
        _ = (∏ i, Ci i ^ c i) * ∏ p : Fin (m' + 1),
              (σ k p) ^ (∑ i, c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
                (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ))) := by
              congr 1
              exact Finset.prod_congr rfl fun p _ => (Real.rpow_sum_of_pos (hσ_pos k p) _ _).symm
    have hden_pos : 0 < C_low * ∏ p : Fin (m' + 1), (σ k p) ^ (κ p.succ - κ p.castSucc) :=
      mul_pos hClow_pos (Finset.prod_pos fun p _ => pow_pos (hσ_pos k p) _)
    have hnum_rhs_nn : 0 ≤ (∏ i, Ci i ^ c i) * ∏ p : Fin (m' + 1),
        (σ k p) ^ (∑ i, c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
          (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ))) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hCi_pos i) _).le)
        (Finset.prod_nonneg fun p _ => (Real.rpow_pos_of_pos (hσ_pos k p) _).le)
    have hdiv_le :
        (∏ i, (LinearMap.det (A k i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c (A k)) ≤
        ((∏ i, Ci i ^ c i) * ∏ p : Fin (m' + 1),
            (σ k p) ^ (∑ i, c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
              (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ)))) /
          (C_low * ∏ p : Fin (m' + 1), (σ k p) ^ (κ p.succ - κ p.castSucc)) :=
      div_le_div₀ hnum_rhs_nn hnum_le hden_pos hlow
    refine hdiv_le.trans_eq ?_
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    rw [← prod_rpow_sub_eq_prod_div_rpow (hσ_pos k) hs0 hs_last]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hle_κ : κ p.castSucc ≤ κ p.succ := (hκ_strict (Fin.castSucc_lt_succ (i := p))).le
    rw [← Real.rpow_natCast, ← Real.rpow_sub (hσ_pos k p), Nat.cast_sub hle_κ]
    congr 1
    dsimp only [s]
    have hsum_sub : ∑ i, c i * ((Module.finrank ℝ ((V p.succ).map (B i)) : ℝ) -
        (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ)) =
        (∑ i, c i * (Module.finrank ℝ ((V p.succ).map (B i)) : ℝ)) -
          (∑ i, c i * (Module.finrank ℝ ((V p.castSucc).map (B i)) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hprod_tend_zero : Tendsto (fun k => C_tot *
      ∏ q : Fin m', (σ k q.castSucc / σ k q.succ) ^ (s q.castSucc.succ)) atTop (𝓝 0) := by
    have h0_fin : ∏ q : Fin m', (0 : ℝ) ^ (s q.castSucc.succ) = 0 := by
      let q₀ : Fin m' := ⟨0, hm'_pos⟩
      have hsq0 : s q₀.castSucc.succ ≠ 0 := (hs_pos q₀).ne'
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (Real.zero_rpow hsq0)
    have htend : Tendsto (fun k => ∏ q : Fin m',
        (σ k q.castSucc / σ k q.succ) ^ (s q.castSucc.succ)) atTop (𝓝 0) := by
      rw [← h0_fin]
      exact tendsto_finsetProd Finset.univ fun q _ =>
        (Real.continuousAt_rpow_const 0 (s q.castSucc.succ) (Or.inr (hs_pos q).le)).tendsto.comp
          (hσ_ratio_zero q)
    simpa using htend.const_mul C_tot
  exact squeeze_zero' (Eventually.of_forall fun k =>
      div_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hA k i).det_pos _).le)
        (hM k).det_pos.le)
    hev_upper hprod_tend_zero

/-- **Core Flag Compactness Dichotomy** for a simple datum: every sequence `A k` of
positive-definite tuples normalized by `trace M(A k) = 1` has a subsequence along which either
the Gaussian ratio `D` converges to `D(A_lim)` for a symmetric PSD limit with `M(A_lim)`
positive definite, or `D → 0`. -/
private lemma flag_subseq_dichotomy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hn : 0 < Module.finrank ℝ E)
    (hscale : ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ))
    (hsurj : ∀ i, Function.Surjective (B i))
    (hstrict : ∀ V : Submodule ℝ E, 0 < Module.finrank ℝ V →
      Module.finrank ℝ V < Module.finrank ℝ E →
      (Module.finrank ℝ V : ℝ) < ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ))
    {A : ℕ → ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ k i, IsPosDef (A k i))
    (htr : ∀ k, LinearMap.trace ℝ E (brascampLiebDatumOp B c (A k)) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ A_lim : ∀ i, F i →ₗ[ℝ] F i,
        (∀ i, (A_lim i).IsSymmetric ∧ ∀ y, 0 ≤ ⟪A_lim i y, y⟫) ∧
        IsPosDef (brascampLiebDatumOp B c A_lim) ∧
        Tendsto (fun j => (∏ i, (LinearMap.det (A (φ j) i)) ^ c i) /
          LinearMap.det (brascampLiebDatumOp B c (A (φ j)))) atTop
          (𝓝 ((∏ i, (LinearMap.det (A_lim i)) ^ c i) /
            LinearMap.det (brascampLiebDatumOp B c A_lim)))) ∨
      Tendsto (fun j => (∏ i, (LinearMap.det (A (φ j) i)) ^ c i) /
        LinearMap.det (brascampLiebDatumOp B c (A (φ j)))) atTop (𝓝 0)) := by
  let n := Module.finrank ℝ E
  -- First note that `⋂ ker B_i = ⊥`, so `M(A k)` is `IsPosDef`.
  have hker_bot : ∀ x : E, x ≠ 0 → ∃ i, B i x ≠ 0 := by
    intro x hx
    by_contra hall
    push Not at hall
    let K : Submodule ℝ E :=
      { carrier := {y | ∀ i, B i y = 0}
        add_mem' := fun hy hz i => by rw [map_add, hy i, hz i, add_zero]
        zero_mem' := fun i => map_zero (B i)
        smul_mem' := fun r _ hy i => by rw [map_smul, hy i, smul_zero] }
    have hxK : x ∈ K := hall
    have hK_pos : 0 < Module.finrank ℝ K := by
      have : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h0 => hx (congrArg Subtype.val h0)⟩⟩
      exact Module.finrank_pos
    have hK_map : ∀ i, K.map (B i) = ⊥ := fun i => by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨z, hz, rfl⟩
      exact hz i
    by_cases hK_lt : Module.finrank ℝ K < n
    · have hlt := hstrict K hK_pos hK_lt
      have hdim0 : ∀ i, Module.finrank ℝ (K.map (B i)) = 0 := fun i => by
        rw [hK_map i, finrank_bot]
      simp_rw [hdim0, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hlt
      linarith [Nat.cast_pos (α := ℝ).mpr hK_pos]
    · have hK_top : K = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K) (not_lt.mp hK_lt))
      have hF0 : ∀ i, Module.finrank ℝ (F i) = 0 := fun i => by
        have h1 : (⊤ : Submodule ℝ E).map (B i) = ⊥ := hK_top ▸ hK_map i
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr (hsurj i)] at h1
        rw [← finrank_top (R := ℝ) (M := F i), h1, finrank_bot]
      simp_rw [hF0, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hscale
      have h0 : Module.finrank ℝ E = 0 := Nat.cast_eq_zero.mp hscale.symm
      omega
  have hM : ∀ k, IsPosDef (brascampLiebDatumOp B c (A k)) := fun k => by
    refine ⟨brascampLiebDatumOp_isSymmetric B c (fun i => (hA k i).isSymmetric), fun x hx => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hker_bot x hx
    rw [inner_brascampLiebDatumOp]
    have hle : c i₀ * ⟪A k i₀ (B i₀ x), B i₀ x⟫ ≤
        ∑ i, c i * ⟪A k i (B i x), B i x⟫ :=
      Finset.single_le_sum (f := fun i => c i * ⟪A k i (B i x), B i x⟫)
        (fun i _ => mul_nonneg (hc i).le ((hA k i).inner_nonneg _)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (mul_pos (hc i₀) ((hA k i₀).2 _ hi₀)) hle
  obtain ⟨R, _, hR⟩ := exists_opNorm_bound_of_surjective_trace_eq_one hc hsurj
  -- Pack `(A k, e k, r k)` into a compact product space and extract a convergent subsequence.
  let μ : ℕ → Fin n → ℝ := fun k a => (hM k).isSymmetric.eigenvalues rfl a.rev
  let e : ℕ → Fin n → E := fun k a => (hM k).isSymmetric.eigenvectorBasis rfl a.rev
  let r : ℕ → Fin (n - 1) → ℝ := fun k a =>
    μ k ⟨a.val, by omega⟩ / μ k ⟨a.val + 1, by omega⟩
  let seq : ℕ → (∀ i, F i →L[ℝ] F i) × (Fin n → E) × (Fin (n - 1) → ℝ) := fun k =>
    (fun i => (A k i).toContinuousLinearMap, e k, r k)
  let Kset : Set ((∀ i, F i →L[ℝ] F i) × (Fin n → E) × (Fin (n - 1) → ℝ)) :=
    (Set.univ.pi fun i => closedBall (0 : F i →L[ℝ] F i) (R i)) ×ˢ
    ((Set.univ.pi fun _ : Fin n => sphere (0 : E) 1) ×ˢ
      (Set.univ.pi fun _ : Fin (n - 1) => Icc (0 : ℝ) 1))
  have hK_compact : IsCompact Kset :=
    (isCompact_univ_pi fun i => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_sphere _ _).prod
        (isCompact_univ_pi fun _ => isCompact_Icc))
  have hseq_mem : ∀ k, seq k ∈ Kset := fun k => by
    refine ⟨fun i _ => ?_, fun a _ => ?_, fun a _ => ?_⟩
    · rw [mem_closedBall, dist_zero_right]; exact hR (A k) (hA k) (htr k) i
    · rw [mem_sphere, dist_zero_right]
      exact ((hM k).isSymmetric.eigenvectorBasis rfl).orthonormal.1 a.rev
    · refine ⟨div_nonneg ((hM k).eigenvalues_pos _).le ((hM k).eigenvalues_pos _).le,
        (div_le_one ((hM k).eigenvalues_pos _)).mpr ?_⟩
      exact (hM k).isSymmetric.eigenvalues_antitone rfl
        (Fin.rev_le_rev.mpr (Fin.le_def.mpr (by dsimp; omega)))
  obtain ⟨⟨A_lim_clm, e_lim_vec, r_lim⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hK_compact.tendsto_subseq hseq_mem
  have hA_tend : ∀ i,
      Tendsto (fun j => (A (φ j) i).toContinuousLinearMap) atTop (𝓝 (A_lim_clm i)) :=
    fun i => (continuous_apply i).tendsto _ |>.comp (continuous_fst.tendsto _ |>.comp hφ_tend)
  have he_tend : ∀ a : Fin n, Tendsto (fun j => e (φ j) a) atTop (𝓝 (e_lim_vec a)) :=
    fun a => (continuous_apply a).tendsto _ |>.comp
      (continuous_fst.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hφ_tend))
  have hr_tend : ∀ a : Fin (n - 1), Tendsto (fun j => r (φ j) a) atTop (𝓝 (r_lim a)) :=
    fun a => (continuous_apply a).tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hφ_tend))
  have hr_nn : ∀ a : Fin (n - 1), 0 ≤ r_lim a := fun a => (hlim_mem.2.2 a trivial).1
  -- Show `e_lim_vec` is an orthonormal basis of `E`.
  have he_lim_on : Orthonormal ℝ e_lim_vec := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · have ht : Tendsto (fun j => ‖e (φ j) a‖) atTop (𝓝 ‖e_lim_vec a‖) :=
        (continuous_norm.tendsto _).comp (he_tend a)
      have h1 : ∀ j, ‖e (φ j) a‖ = 1 := fun j =>
        ((hM (φ j)).isSymmetric.eigenvectorBasis rfl).orthonormal.1 a.rev
      simp_rw [h1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · have ht : Tendsto (fun j => ⟪e (φ j) a, e (φ j) b⟫) atTop
          (𝓝 ⟪e_lim_vec a, e_lim_vec b⟫) := (he_tend a).inner (he_tend b)
      have h0 : ∀ j, ⟪e (φ j) a, e (φ j) b⟫ = 0 := fun j =>
        ((hM (φ j)).isSymmetric.eigenvectorBasis rfl).orthonormal.2
          (fun h => hab (Fin.rev_injective h))
      simp_rw [h0] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  have he_lim_sp : ⊤ ≤ Submodule.span ℝ (Set.range e_lim_vec) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let hB := basisOfLinearIndependentOfCardEqFinrank he_lim_on.linearIndependent
      (Fintype.card_fin n)
    have hcoe : (hB : Fin n → E) = e_lim_vec := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    rw [← hcoe, hB.span_eq]
  let e_lim : OrthonormalBasis (Fin n) ℝ E := OrthonormalBasis.mk he_lim_on he_lim_sp
  have he_tend' : ∀ a : Fin n, Tendsto (fun j => e (φ j) a) atTop (𝓝 (e_lim a)) := fun a => by
    simpa [e_lim] using he_tend a
  refine ⟨φ, hφ_mono, ?_⟩
  by_cases hdeg : ∃ a : Fin (n - 1), r_lim a = 0
  · right
    exact flag_case2_tendsto_zero hc hn hscale hsurj hstrict
      (fun j i => hA (φ j) i) (fun j => hM (φ j)) he_tend' hr_tend hr_nn hdeg
  · left
    push Not at hdeg
    have hr_pos : ∀ a : Fin (n - 1), 0 < r_lim a := fun a =>
      lt_of_le_of_ne (hr_nn a) (Ne.symm (hdeg a))
    let A_lim : ∀ i, F i →ₗ[ℝ] F i := fun i => (A_lim_clm i).toLinearMap
    have hAlim_symm_nn : ∀ i, (A_lim i).IsSymmetric ∧ ∀ y, 0 ≤ ⟪A_lim i y, y⟫ := fun i => by
      have happ : ∀ y : F i, Tendsto (fun j => A (φ j) i y) atTop (𝓝 (A_lim i y)) := fun y =>
        (ContinuousLinearMap.apply ℝ (F i) y).continuous.tendsto _ |>.comp (hA_tend i)
      refine ⟨fun y z => ?_, fun y => ?_⟩
      · have h1 : Tendsto (fun j => ⟪A (φ j) i y, z⟫) atTop (𝓝 ⟪A_lim i y, z⟫) :=
          (happ y).inner (tendsto_const_nhds (x := z))
        have h2 : Tendsto (fun j => ⟪y, A (φ j) i z⟫) atTop (𝓝 ⟪y, A_lim i z⟫) :=
          (tendsto_const_nhds (x := y)).inner (happ z)
        have heq : ∀ j, ⟪A (φ j) i y, z⟫ = ⟪y, A (φ j) i z⟫ := fun j =>
          (hA (φ j) i).isSymmetric y z
        simp_rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      · have h3 : Tendsto (fun j => ⟪A (φ j) i y, y⟫) atTop (𝓝 ⟪A_lim i y, y⟫) :=
          (happ y).inner (tendsto_const_nhds (x := y))
        exact ge_of_tendsto h3 (Eventually.of_forall fun j => (hA (φ j) i).inner_nonneg y)
    -- `M(A (φ j)) → M(A_lim)` in operator norm.
    have hM_tend : Tendsto (fun j => (brascampLiebDatumOp B c (A (φ j))).toContinuousLinearMap)
        atTop (𝓝 (brascampLiebDatumOp B c A_lim).toContinuousLinearMap) := by
      refine tendsto_toContinuousLinearMap_of_orthonormalBasis (stdOrthonormalBasis ℝ E) fun a => ?_
      simp only [brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      refine (((LinearMap.adjoint (B i)).continuous_of_finiteDimensional.tendsto _).comp
        ?_).const_smul (c i)
      exact (ContinuousLinearMap.apply ℝ (F i) _).continuous.tendsto _ |>.comp (hA_tend i)
    -- Since every ratio `r_lim a > 0` and `μ (φ j) (n - 1) ≥ 1 / n`, `μ (φ j) 0` is bounded away
    -- from `0`, so `M(A_lim)` is strictly positive definite.
    have hμ_ratio_prod : ∀ j, μ (φ j) ⟨0, hn⟩ / μ (φ j) ⟨n - 1, by omega⟩ =
        ∏ a : Fin (n - 1), r (φ j) a := fun j => by
      suffices haux : ∀ d : ℕ, (hd : d < n) →
          μ (φ j) ⟨0, hn⟩ / μ (φ j) ⟨d, hd⟩ =
            ∏ a : Fin d, r (φ j) ⟨a.val, by omega⟩ by
        have h1 := haux (n - 1) (by omega)
        simpa using h1
      intro d
      induction d with
      | zero =>
        intro _
        rw [Fin.prod_univ_zero, div_self ((hM (φ j)).eigenvalues_pos _).ne']
      | succ d ih =>
        intro hd
        rw [Fin.prod_univ_castSucc]
        have hprod_eq : ∏ i : Fin d, r (φ j) ⟨i.castSucc.val, by omega⟩ =
            ∏ a : Fin d, r (φ j) ⟨a.val, by omega⟩ := rfl
        rw [hprod_eq, ← ih (by omega)]
        have hne : μ (φ j) ⟨d, by omega⟩ ≠ 0 := ((hM (φ j)).eigenvalues_pos _).ne'
        change μ (φ j) ⟨0, hn⟩ / μ (φ j) ⟨d + 1, hd⟩ =
          (μ (φ j) ⟨0, hn⟩ / μ (φ j) ⟨d, by omega⟩) *
            (μ (φ j) ⟨d, by omega⟩ / μ (φ j) ⟨d + 1, hd⟩)
        field_simp [hne]
    have hprod_tend : Tendsto (fun j => μ (φ j) ⟨0, hn⟩ / μ (φ j) ⟨n - 1, by omega⟩) atTop
        (𝓝 (∏ a : Fin (n - 1), r_lim a)) := by
      simp_rw [hμ_ratio_prod]
      exact tendsto_finsetProd Finset.univ fun a _ => hr_tend a
    set ρ : ℝ := ∏ a : Fin (n - 1), r_lim a
    have hρ_pos : 0 < ρ := Finset.prod_pos fun a _ => hr_pos a
    have hμ_max_ge : ∀ j, (n : ℝ)⁻¹ ≤ μ (φ j) ⟨n - 1, by omega⟩ := fun j => by
      have hsum : ∑ a : Fin n, μ (φ j) a = 1 := by
        have h1 := isSymmetric_trace_eq_sum_eigenvalues (hM (φ j)).isSymmetric
        rw [htr (φ j)] at h1
        exact (Equiv.sum_comp Fin.revPerm
          (fun a => (hM (φ j)).isSymmetric.eigenvalues rfl a)).trans h1.symm
      have hle : ∑ a : Fin n, μ (φ j) a ≤ (n : ℝ) * μ (φ j) ⟨n - 1, by omega⟩ := by
        calc
          ∑ a : Fin n, μ (φ j) a ≤ ∑ _a : Fin n, μ (φ j) ⟨n - 1, by omega⟩ :=
            Finset.sum_le_sum fun a _ => (hM (φ j)).isSymmetric.eigenvalues_antitone rfl
              (Fin.rev_le_rev.mpr (Fin.le_def.mpr (by dsimp; omega)))
          _ = (n : ℝ) * μ (φ j) ⟨n - 1, by omega⟩ := by simp
      rw [hsum] at hle
      have h1 := (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hle
      rwa [mul_one] at h1
    have hMlim_posDef : IsPosDef (brascampLiebDatumOp B c A_lim) := by
      refine ⟨brascampLiebDatumOp_isSymmetric B c (fun i => (hAlim_symm_nn i).1), fun x hx => ?_⟩
      have hev : ∀ᶠ j in atTop, (ρ / 2) * (n : ℝ)⁻¹ * ‖x‖ ^ 2 ≤
          ⟪brascampLiebDatumOp B c (A (φ j)) x, x⟫ := by
        have hmem : Ioi (ρ / 2) ∈ 𝓝 ρ := Ioi_mem_nhds (half_lt_self hρ_pos)
        filter_upwards [hprod_tend hmem] with j hj
        have hμ0 : (ρ / 2) * (n : ℝ)⁻¹ ≤ μ (φ j) ⟨0, hn⟩ := by
          have h1 : (ρ / 2) * μ (φ j) ⟨n - 1, by omega⟩ ≤ μ (φ j) ⟨0, hn⟩ :=
            (le_div_iff₀ ((hM (φ j)).eigenvalues_pos _)).mp (le_of_lt hj)
          exact (mul_le_mul_of_nonneg_left (hμ_max_ge j) (half_pos hρ_pos).le).trans h1
        have hquad : μ (φ j) ⟨0, hn⟩ * ‖x‖ ^ 2 ≤ ⟪brascampLiebDatumOp B c (A (φ j)) x, x⟫ := by
          have hMsym := (hM (φ j)).isSymmetric
          let b := hMsym.eigenvectorBasis rfl
          have hMx : brascampLiebDatumOp B c (A (φ j)) x =
              ∑ k, (hMsym.eigenvalues rfl k * ⟪x, b k⟫) • b k := by
            have hx_repr : x = ∑ k, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
            conv_lhs => rw [hx_repr]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, show brascampLiebDatumOp B c (A (φ j)) (b k) =
                hMsym.eigenvalues rfl k • b k from hMsym.apply_eigenvectorBasis rfl k,
              smul_smul, real_inner_comm, mul_comm]
          have hinner : ⟪brascampLiebDatumOp B c (A (φ j)) x, x⟫ =
              ∑ k, hMsym.eigenvalues rfl k * ⟪x, b k⟫ ^ 2 := by
            rw [hMx, sum_inner]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b k) x]; ring
          have hx_sq : ∑ k, ⟪x, b k⟫ ^ 2 = ‖x‖ ^ 2 := by
            simpa [real_inner_comm] using b.sum_sq_inner_right x
          rw [hinner, ← hx_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact hMsym.eigenvalues_antitone rfl
            (Fin.le_def.mpr (by simp [Fin.rev]; omega))
        exact (mul_le_mul_of_nonneg_right hμ0 (sq_nonneg _)).trans hquad
      have hquad_tend : Tendsto (fun j => ⟪brascampLiebDatumOp B c (A (φ j)) x, x⟫) atTop
          (𝓝 ⟪brascampLiebDatumOp B c A_lim x, x⟫) :=
        ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _ |>.comp hM_tend).inner
          (tendsto_const_nhds (x := x))
      have hle_lim := ge_of_tendsto hquad_tend hev
      have hpos_x : 0 < (ρ / 2) * (n : ℝ)⁻¹ * ‖x‖ ^ 2 :=
        mul_pos (mul_pos (half_pos hρ_pos) (inv_pos.mpr (Nat.cast_pos.mpr hn)))
          (sq_pos_of_pos (norm_pos_iff.mpr hx))
      linarith
    refine ⟨A_lim, hAlim_symm_nn, hMlim_posDef, ?_⟩
    have hdetA_tend : ∀ i, Tendsto (fun j => (LinearMap.det (A (φ j) i)) ^ c i) atTop
        (𝓝 ((LinearMap.det (A_lim i)) ^ c i)) := fun i =>
      (Real.continuousAt_rpow_const _ (c i) (Or.inr (hc i).le)).tendsto.comp
        ((continuous_det_clm.tendsto _).comp (hA_tend i))
    have hdetM_tend : Tendsto (fun j => LinearMap.det (brascampLiebDatumOp B c (A (φ j)))) atTop
        (𝓝 (LinearMap.det (brascampLiebDatumOp B c A_lim))) :=
      (continuous_det_clm.tendsto _).comp hM_tend
    exact (tendsto_finsetProd Finset.univ fun i _ => hdetA_tend i).div hdetM_tend
      hMlim_posDef.det_ne_zero

/-- For a simple datum, `brascampLiebGaussianConst B c < ⊤` AND the supremum is attained by a
positive-definite tuple `(A i)` with `brascampLiebDatumOp B c A` positive definite. -/
private lemma brascampLiebGaussianConst_lt_top_and_maximizer_of_simple
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hn : 0 < Module.finrank ℝ E)
    (hscale : ∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ))
    (hsurj : ∀ i, Function.Surjective (B i))
    (hstrict : ∀ V : Submodule ℝ E, 0 < Module.finrank ℝ V →
      Module.finrank ℝ V < Module.finrank ℝ E →
      (Module.finrank ℝ V : ℝ) < ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) :
    brascampLiebGaussianConst B c < ⊤ ∧
      ∃ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) ∧
        IsPosDef (brascampLiebDatumOp B c A) ∧
        ∀ (A' : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A' i)) →
          (∏ i, (LinearMap.det (A' i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c A') ≤
            (∏ i, (LinearMap.det (A i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c A) := by
  -- Helper: `M(A)` is always `IsPosDef` for `IsPosDef A`, and `D(t • A) = D(A)`.
  have hM_posDef : ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) →
      IsPosDef (brascampLiebDatumOp B c A) := fun A hA => by
    refine ⟨brascampLiebDatumOp_isSymmetric B c (fun i => (hA i).isSymmetric), fun x hx => ?_⟩
    by_contra hle
    push Not at hle
    have h0 : ⟪brascampLiebDatumOp B c A x, x⟫ = 0 :=
      le_antisymm hle (inner_brascampLiebDatumOp_nonneg B (fun i => (hc i).le) hA x)
    rw [inner_brascampLiebDatumOp] at h0
    have hBx : ∀ i, B i x = 0 := fun i => by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hc j).le ((hA j).inner_nonneg _))).mp h0 i (Finset.mem_univ i)
      have hinner0 : ⟪A i (B i x), B i x⟫ = 0 := (mul_eq_zero.mp hi0).resolve_left (hc i).ne'
      by_contra hne
      exact (hA i).2 _ hne |>.ne' hinner0
    let K : Submodule ℝ E :=
      { carrier := {y | ∀ i, B i y = 0}
        add_mem' := fun hy hz i => by rw [map_add, hy i, hz i, add_zero]
        zero_mem' := fun i => map_zero (B i)
        smul_mem' := fun r _ hy i => by rw [map_smul, hy i, smul_zero] }
    have hK_pos : 0 < Module.finrank ℝ K := by
      have : Nontrivial K := ⟨⟨⟨x, hBx⟩, 0, fun h0' => hx (congrArg Subtype.val h0')⟩⟩
      exact Module.finrank_pos
    have hK_map : ∀ i, K.map (B i) = ⊥ := fun i => by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩; exact hz i
    by_cases hK_lt : Module.finrank ℝ K < Module.finrank ℝ E
    · have hlt := hstrict K hK_pos hK_lt
      have hdim0 : ∀ i, Module.finrank ℝ (K.map (B i)) = 0 := fun i => by
        rw [hK_map i, finrank_bot]
      simp_rw [hdim0, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hlt
      linarith [Nat.cast_pos (α := ℝ).mpr hK_pos]
    · have hK_top : K = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K) (not_lt.mp hK_lt))
      have hF0 : ∀ i, Module.finrank ℝ (F i) = 0 := fun i => by
        have h1 : (⊤ : Submodule ℝ E).map (B i) = ⊥ := hK_top ▸ hK_map i
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr (hsurj i)] at h1
        rw [← finrank_top (R := ℝ) (M := F i), h1, finrank_bot]
      simp_rw [hF0, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hscale
      have h0' : Module.finrank ℝ E = 0 := Nat.cast_eq_zero.mp hscale.symm
      omega
  let D : (∀ i, F i →ₗ[ℝ] F i) → ℝ := fun A =>
    (∏ i, (LinearMap.det (A i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c A)
  have hD_scale : ∀ (A : ∀ i, F i →ₗ[ℝ] F i) (t : ℝ), 0 < t →
      (∀ i, IsPosDef (A i)) → D (fun i => t • A i) = D A := fun A t ht hA => by
    dsimp only [D]
    have hMt : brascampLiebDatumOp B c (fun i => t • A i) = t • brascampLiebDatumOp B c A := by
      ext x
      simp only [brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, mul_comm]
    have hnum : ∏ i, (LinearMap.det (t • A i)) ^ c i =
        t ^ (Module.finrank ℝ E : ℝ) * ∏ i, (LinearMap.det (A i)) ^ c i := by
      have h1 : ∀ i, (LinearMap.det (t • A i)) ^ c i =
          t ^ (c i * (Module.finrank ℝ (F i) : ℝ)) * (LinearMap.det (A i)) ^ c i := fun i => by
        rw [LinearMap.det_smul, Real.mul_rpow (pow_nonneg ht.le _) (hA i).det_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm (Module.finrank ℝ (F i) : ℝ) (c i)]
      simp_rw [h1, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht, hscale]
    rw [hnum, hMt, LinearMap.det_smul, ← Real.rpow_natCast,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']
  have hnorm_A : ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) →
      ∃ A', (∀ i, IsPosDef (A' i)) ∧ LinearMap.trace ℝ E (brascampLiebDatumOp B c A') = 1 ∧
        D A' = D A := fun A hA => by
    have htr_pos : 0 < LinearMap.trace ℝ E (brascampLiebDatumOp B c A) := by
      rw [isSymmetric_trace_eq_sum_eigenvalues (hM_posDef A hA).isSymmetric]
      exact Finset.sum_pos (fun k _ => (hM_posDef A hA).eigenvalues_pos k)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let t := (LinearMap.trace ℝ E (brascampLiebDatumOp B c A))⁻¹
    have ht : 0 < t := inv_pos.mpr htr_pos
    refine ⟨fun i => t • A i, fun i => (hA i).smul ht, ?_, hD_scale A t ht hA⟩
    have hMt : brascampLiebDatumOp B c (fun i => t • A i) = t • brascampLiebDatumOp B c A := by
      ext x
      simp only [brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, mul_comm]
    rw [hMt, map_smul, smul_eq_mul, inv_mul_cancel₀ htr_pos.ne']
  -- Step 1: `D` is bounded above on all positive-definite tuples.
  have hbdd : ∃ U : ℝ, ∀ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) → D A ≤ U := by
    by_contra hunbdd
    push Not at hunbdd
    have hex : ∀ k : ℕ, ∃ A : ∀ i, F i →ₗ[ℝ] F i, (∀ i, IsPosDef (A i)) ∧
        LinearMap.trace ℝ E (brascampLiebDatumOp B c A) = 1 ∧ (k : ℝ) + 1 ≤ D A := fun k => by
      obtain ⟨A₀, hA₀, hgt⟩ := hunbdd ((k : ℝ) + 1)
      obtain ⟨A', hA', htr', hD'⟩ := hnorm_A A₀ hA₀
      exact ⟨A', hA', htr', hD' ▸ hgt.le⟩
    choose Ak hAk htrk hDk using hex
    obtain ⟨φ, hφ_mono, hcase⟩ := flag_subseq_dichotomy hc hn hscale hsurj hstrict hAk htrk
    have hdiv : ∀ j : ℕ, (j : ℝ) + 1 ≤ D (Ak (φ j)) := fun j =>
      le_trans (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1) (hDk (φ j))
    rcases hcase with ⟨A_lim, _, _, htend⟩ | htend
    · set L := D A_lim
      have hev := htend (Iio_mem_nhds (lt_add_one L))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      let j₀ := max N (Nat.ceil (max L 0) + 1)
      have hj1 : D (Ak (φ j₀)) < L + 1 := hN j₀ (le_max_left _ _)
      have hj2 : L + 1 ≤ (j₀ : ℝ) + 1 := by
        have h1 : max L 0 ≤ (Nat.ceil (max L 0) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (max L 0) + 1 : ℝ) ≤ (j₀ : ℝ) := by
          exact_mod_cast le_max_right N (Nat.ceil (max L 0) + 1)
        linarith [le_max_left L 0]
      linarith [hdiv j₀]
    · have hev := htend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have h1 : D (Ak (φ N)) < 1 / 2 := hN N le_rfl
      have h2 := hdiv N
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
  -- Step 2: extract a positive-definite maximizer `A_max` achieving `S = sSup {D A}`.
  let vals : Set ℝ := {r | ∃ (A : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A i)) ∧ D A = r}
  have hvals_ne : vals.Nonempty := ⟨D (fun _ => LinearMap.id), _, fun _ => IsPosDef.id, rfl⟩
  have hvals_bdd : BddAbove vals := by
    obtain ⟨U, hU⟩ := hbdd
    exact ⟨U, fun r ⟨A, hA, hr⟩ => hr ▸ hU A hA⟩
  set S : ℝ := sSup vals
  have hS_pos : 0 < S := by
    have hD_id_pos : 0 < D (fun _ => LinearMap.id) :=
      div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos IsPosDef.id.det_pos _)
        (hM_posDef _ fun _ => IsPosDef.id).det_pos
    exact hD_id_pos.trans_le (le_csSup hvals_bdd ⟨_, fun _ => IsPosDef.id, rfl⟩)
  have hex_seq : ∀ k : ℕ, ∃ A : ∀ i, F i →ₗ[ℝ] F i, (∀ i, IsPosDef (A i)) ∧
      LinearMap.trace ℝ E (brascampLiebDatumOp B c A) = 1 ∧
      S - 1 / ((k : ℝ) + 1) ≤ D A := fun k => by
    have hlt : S - 1 / ((k : ℝ) + 1) < S := sub_lt_self S (by positivity)
    obtain ⟨r, ⟨A₀, hA₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hvals_ne hlt
    obtain ⟨A', hA', htr', hD'⟩ := hnorm_A A₀ hA₀
    exact ⟨A', hA', htr', hD' ▸ hgt.le⟩
  choose Ak hAk htrk hDk using hex_seq
  obtain ⟨φ, hφ_mono, hcase⟩ := flag_subseq_dichotomy hc hn hscale hsurj hstrict hAk htrk
  have hD_tend_S : Tendsto (fun j => D (Ak (φ j))) atTop (𝓝 S) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun j : ℕ => S - 1 / ((φ j : ℝ) + 1)) (h := fun _ => S) ?_ tendsto_const_nhds
      (fun j => hDk (φ j)) (fun j => le_csSup hvals_bdd ⟨Ak (φ j), hAk (φ j), rfl⟩)
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub h1
  rcases hcase with ⟨A_lim, hAlim_snn, hMlim_posDef, htend_lim⟩ | htend_zero
  · have hD_lim_eq : D A_lim = S := tendsto_nhds_unique htend_lim hD_tend_S
    have hAlim_posDef : ∀ i, IsPosDef (A_lim i) := fun i => by
      refine IsPosDef.of_isSymmetric_nonneg_det_pos (hAlim_snn i).1 (hAlim_snn i).2 ?_
      have hdet_nn : 0 ≤ LinearMap.det (A_lim i) :=
        det_nonneg_of_isSymmetric_nonneg (hAlim_snn i).1 (hAlim_snn i).2
      rcases hdet_nn.eq_or_lt with h0 | hpos
      · exfalso
        have hprod0 : ∏ j, (LinearMap.det (A_lim j)) ^ c j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h0, Real.zero_rpow (hc i).ne'])
        have hD0 : D A_lim = 0 := by simp [D, hprod0]
        linarith
      · exact hpos
    have hmax : ∀ (A' : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A' i)) → D A' ≤ D A_lim :=
      fun A' hA' => hD_lim_eq.symm ▸ le_csSup hvals_bdd ⟨A', hA', rfl⟩
    have hfin : brascampLiebGaussianConst B c < ⊤ := by
      have hle_const : brascampLiebGaussianConst B c ≤ ENNReal.ofReal (S ^ (1 / 2 : ℝ)) := by
        refine iSup₂_le fun A' hA' => ?_
        have hM' := hM_posDef A' hA'
        have hnum : ∏ i, ENNReal.ofReal (LinearMap.det (A' i)) ^ c i =
            ENNReal.ofReal (∏ i, (LinearMap.det (A' i)) ^ c i) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hA' i).det_pos.le _)]
          exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_pos (hA' i).det_pos
        rw [hnum, ← ENNReal.ofReal_div_of_pos hM'.det_pos,
          ENNReal.ofReal_rpow_of_pos (div_pos
            (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA' i).det_pos _) hM'.det_pos)]
        have hDA'_nn : 0 ≤ D A' :=
          div_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hA' i).det_pos _).le)
            hM'.det_pos.le
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hDA'_nn ?_ (by norm_num))
        exact le_csSup hvals_bdd ⟨A', hA', rfl⟩
      exact hle_const.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hfin, A_lim, hAlim_posDef, hMlim_posDef, hmax⟩
  · exfalso
    have hS0 : S = 0 := tendsto_nhds_unique hD_tend_S htend_zero
    linarith

private lemma hasDerivAt_prod_one_add_mul {m : ℕ} (lam : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ k : Fin m, (1 + t * lam k)) (∑ k : Fin m, lam k) 0 := by
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun (k : Fin m) (t : ℝ) => 1 + t * lam k)
    (f' := fun k => lam k) (x := (0 : ℝ))
    (fun k _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lam k)).const_add 1)
  simpa using hd

/-- Derivative at `t = 0` of `t ↦ Real.log (LinearMap.det (P + t • K))` for positive-definite `P`
and symmetric `K`. -/
private lemma hasDerivAt_log_det_add_smul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P K : V →ₗ[ℝ] V} (hP : IsPosDef P) (hK : K.IsSymmetric) :
    HasDerivAt (fun t : ℝ => Real.log (LinearMap.det (P + t • K)))
      (LinearMap.trace ℝ V (posDefPow hP (-1) ∘ₗ K)) 0 := by
  generalize hPs : posDefPow hP (1 / 2) = P_sqrt
  generalize hPi : posDefPow hP (-(1 / 2)) = P_invSqrt
  have hP_invSqrt_symm : P_invSqrt.IsSymmetric :=
    hPi ▸ (posDefPow_isPosDef hP (-(1 / 2))).isSymmetric
  have hcomp_id : P_sqrt ∘ₗ P_invSqrt = LinearMap.id := by
    rw [← hPs, ← hPi, posDefPow_comp, add_neg_cancel, posDefPow_zero]
  have hcomp_id' : P_invSqrt ∘ₗ P_sqrt = LinearMap.id := by
    rw [← hPs, ← hPi, posDefPow_comp, neg_add_cancel, posDefPow_zero]
  have hcomp_P : P_sqrt ∘ₗ P_sqrt = P := by
    rw [← hPs, posDefPow_comp, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, posDefPow_one]
  have hcomp_inv : P_invSqrt ∘ₗ P_invSqrt = posDefPow hP (-1) := by
    rw [← hPi, posDefPow_comp, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num]
  generalize hKt : P_invSqrt ∘ₗ K ∘ₗ P_invSqrt = Ktilde
  have hKtilde_symm : Ktilde.IsSymmetric := fun x y => by
    rw [← hKt]
    simp only [LinearMap.comp_apply]
    rw [hP_invSqrt_symm, hK, hP_invSqrt_symm]
  have hfactor : ∀ t : ℝ,
      P + t • K = P_sqrt ∘ₗ (LinearMap.id + t • Ktilde) ∘ₗ P_sqrt := fun t => by
    ext x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_add, map_smul]
    have hx1 := LinearMap.congr_fun hcomp_P x
    have hx2 := LinearMap.congr_fun hcomp_id' x
    have hx3 := LinearMap.congr_fun hcomp_id (K x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx1 hx2 hx3
    rw [← hKt]
    simp only [LinearMap.comp_apply]
    rw [hx1, hx2, hx3]
  have hdet_eq : ∀ t : ℝ, LinearMap.det (P + t • K) =
      LinearMap.det P * ∏ k : Fin (Module.finrank ℝ V),
        (1 + t * hKtilde_symm.eigenvalues rfl k) := fun t => by
    rw [hfactor t, LinearMap.det_comp, LinearMap.det_comp,
      isSymmetric_det_id_add_smul hKtilde_symm t]
    have hdet_sq : LinearMap.det P_sqrt * LinearMap.det P_sqrt = LinearMap.det P := by
      rw [← LinearMap.det_comp, hcomp_P]
    rw [mul_comm (∏ k, (1 + t * hKtilde_symm.eigenvalues rfl k)), ← mul_assoc, hdet_sq]
  have htr_eq : ∑ k : Fin (Module.finrank ℝ V), hKtilde_symm.eigenvalues rfl k =
      LinearMap.trace ℝ V (posDefPow hP (-1) ∘ₗ K) := by
    rw [← isSymmetric_trace_eq_sum_eigenvalues hKtilde_symm, ← hKt,
      LinearMap.trace_comp_comm' (K ∘ₗ P_invSqrt) P_invSqrt, LinearMap.comp_assoc,
      hcomp_inv, LinearMap.trace_comp_comm']
  have hprod_deriv := hasDerivAt_prod_one_add_mul (hKtilde_symm.eigenvalues rfl)
  have hdet_deriv : HasDerivAt (fun t : ℝ => LinearMap.det (P + t • K))
      (LinearMap.det P * LinearMap.trace ℝ V (posDefPow hP (-1) ∘ₗ K)) 0 := by
    rw [show (fun t : ℝ => LinearMap.det (P + t • K)) =
        (fun t : ℝ => LinearMap.det P * ∏ k : Fin (Module.finrank ℝ V),
          (1 + t * hKtilde_symm.eigenvalues rfl k)) from funext hdet_eq, ← htr_eq]
    exact hprod_deriv.const_mul (LinearMap.det P)
  have hlog := hdet_deriv.log (by simpa using hP.det_ne_zero)
  have hval : (LinearMap.det P * LinearMap.trace ℝ V (posDefPow hP (-1) ∘ₗ K)) /
      LinearMap.det (P + (0 : ℝ) • K) =
      LinearMap.trace ℝ V (posDefPow hP (-1) ∘ₗ K) := by
    simp [mul_div_cancel_left₀ _ hP.det_ne_zero]
  rwa [hval] at hlog

/-- **Euler–Lagrange equation** at a positive-definite Gaussian maximizer:
`B i ∘ₗ M⁻¹ ∘ₗ (B i)* = (A i)⁻¹` for every `i`. -/
private lemma euler_lagrange_of_maximizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {A : ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ i, IsPosDef (A i))
    (hM : IsPosDef (brascampLiebDatumOp B c A))
    (hmax : ∀ (A' : ∀ i, F i →ₗ[ℝ] F i), (∀ i, IsPosDef (A' i)) →
      (∏ i, (LinearMap.det (A' i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c A') ≤
        (∏ i, (LinearMap.det (A i)) ^ c i) / LinearMap.det (brascampLiebDatumOp B c A))
    (i₀ : ι) :
    B i₀ ∘ₗ posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀) = posDefPow (hA i₀) (-1) := by
  classical
  let M := brascampLiebDatumOp B c A
  let Δ : F i₀ →ₗ[ℝ] F i₀ :=
    posDefPow (hA i₀) (-1) - B i₀ ∘ₗ posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀)
  have hΔ_symm : Δ.IsSymmetric := fun y z => by
    simp only [Δ, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right]
    congr 1
    · exact (posDefPow_isPosDef (hA i₀) (-1)).isSymmetric y z
    · rw [← LinearMap.adjoint_inner_right, (posDefPow_isPosDef hM (-1)).isSymmetric,
        LinearMap.adjoint_inner_left]
  -- Perturb `A i₀ ↦ A i₀ + t • Δ` for small `t`.
  have hpert_posDef : ∃ δ > 0, ∀ t : ℝ, |t| < δ → IsPosDef (A i₀ + t • Δ) := by
    by_cases hdim : Module.finrank ℝ (F i₀) = 0
    · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      have : Subsingleton (F i₀) := Module.finrank_zero_iff.mp hdim
      refine ⟨(hA i₀).isSymmetric.add (fun y z => by
        simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [hΔ_symm]), fun y hy => (hy (Subsingleton.elim y 0)).elim⟩
    · have hd_pos : 0 < Module.finrank ℝ (F i₀) := Nat.pos_of_ne_zero hdim
      let klast : Fin (Module.finrank ℝ (F i₀)) := ⟨Module.finrank ℝ (F i₀) - 1, by omega⟩
      have hAsym := (hA i₀).isSymmetric
      set lam : ℝ := hAsym.eigenvalues rfl klast
      have hlam_pos : 0 < lam := (hA i₀).eigenvalues_pos klast
      set N : ℝ := ‖Δ.toContinuousLinearMap‖ + 1
      have hN_pos : 0 < N := by positivity
      refine ⟨lam / (2 * N), by positivity, fun t ht => ?_⟩
      refine ⟨hAsym.add (fun y z => by
        simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [hΔ_symm]), fun y hy => ?_⟩
      have hAy : lam * ‖y‖ ^ 2 ≤ ⟪A i₀ y, y⟫ := by
        let b := hAsym.eigenvectorBasis rfl
        have h1 : ⟪A i₀ y, y⟫ = ∑ k, hAsym.eigenvalues rfl k * ⟪y, b k⟫ ^ 2 := by
          have hy_repr : y = ∑ k, ⟪b k, y⟫ • b k := (b.sum_repr' y).symm
          have hAeq : A i₀ y = ∑ k, (hAsym.eigenvalues rfl k * ⟪y, b k⟫) • b k := by
            conv_lhs => rw [hy_repr]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, show A i₀ (b k) = hAsym.eigenvalues rfl k • b k from
              hAsym.apply_eigenvectorBasis rfl k, smul_smul, real_inner_comm, mul_comm]
          rw [hAeq, sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b k) y]; ring
        have hy_sq : ∑ k, ⟪y, b k⟫ ^ 2 = ‖y‖ ^ 2 := by
          simpa [real_inner_comm] using b.sum_sq_inner_right y
        rw [h1, ← hy_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact hAsym.eigenvalues_antitone rfl (Fin.le_def.mpr (by dsimp [klast]; omega))
      have hΔy : |⟪t • Δ y, y⟫| ≤ (lam / 2) * ‖y‖ ^ 2 := by
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul]
        have hcs : |⟪Δ y, y⟫| ≤ N * ‖y‖ ^ 2 := by
          calc
            |⟪Δ y, y⟫| ≤ ‖Δ y‖ * ‖y‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖Δ.toContinuousLinearMap‖ * ‖y‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (Δ.toContinuousLinearMap.le_opNorm y) (norm_nonneg y)
            _ ≤ (N * ‖y‖) * ‖y‖ := by
                have : ‖Δ.toContinuousLinearMap‖ ≤ N := by dsimp only [N]; linarith
                gcongr
            _ = N * ‖y‖ ^ 2 := by ring
        calc
          |t| * |⟪Δ y, y⟫| ≤ (lam / (2 * N)) * (N * ‖y‖ ^ 2) :=
            mul_le_mul ht.le hcs (abs_nonneg _) (by positivity)
          _ = (lam / 2) * ‖y‖ ^ 2 := by field_simp [hN_pos.ne']
      rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left]
      have hneg := (abs_le.mp hΔy).1
      have hynorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
      nlinarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hpert_posDef
  let K : E →ₗ[ℝ] E := c i₀ • (LinearMap.adjoint (B i₀) ∘ₗ Δ ∘ₗ B i₀)
  have hK_symm : K.IsSymmetric := fun x y => by
    simp only [K, LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    rw [hΔ_symm]
  let φ : ℝ → ℝ := fun t =>
    c i₀ * Real.log (LinearMap.det (A i₀ + t • Δ)) - Real.log (LinearMap.det (M + t • K))
  have hlocalMax : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    have ht_abs : |t| < δ := by simpa [mem_ball, Real.dist_eq] using ht
    let At : ∀ i, F i →ₗ[ℝ] F i := Function.update A i₀ (A i₀ + t • Δ)
    have hAt : ∀ i, IsPosDef (At i) := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp [At, hδ t ht_abs]
      · simp [At, hi, hA i]
    have hMt : brascampLiebDatumOp B c At = M + t • K := by
      ext x
      simp only [brascampLiebDatumOp, M, K, At, LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀,
          c i • LinearMap.adjoint (B i) ((Function.update A i₀ (A i₀ + t • Δ) i) (B i x)) =
          ∑ i ∈ Finset.univ.erase i₀, c i • LinearMap.adjoint (B i) (A i (B i x)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase, Function.update_self, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, smul_add, smul_smul, smul_smul, mul_comm t (c i₀)]
      abel
    have hM_t_pos : 0 < LinearMap.det (M + t • K) := by
      by_contra hle
      push Not at hle
      have hpos : IsPosDef (brascampLiebDatumOp B c At) := by
        refine ⟨brascampLiebDatumOp_isSymmetric B c (fun i => (hAt i).isSymmetric), fun x hx => ?_⟩
        have hMx_pos := hM.2 x hx
        rw [inner_brascampLiebDatumOp] at hMx_pos ⊢
        have hex : ∃ i, B i x ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i, c i * ⟪A i (B i x), B i x⟫ = 0 := by simp [hall]
          linarith
        obtain ⟨i₁, hi₁⟩ := hex
        have hle1 : c i₁ * ⟪At i₁ (B i₁ x), B i₁ x⟫ ≤ ∑ i, c i * ⟪At i (B i x), B i x⟫ :=
          Finset.single_le_sum (f := fun i => c i * ⟪At i (B i x), B i x⟫)
            (fun i _ => mul_nonneg (hc i).le ((hAt i).inner_nonneg _)) (Finset.mem_univ i₁)
        exact lt_of_lt_of_le (mul_pos (hc i₁) ((hAt i₁).2 _ hi₁)) hle1
      rw [hMt] at hpos
      linarith [hpos.det_pos]
    have hle := hmax At hAt
    rw [hMt] at hle
    have hlog_le := Real.log_le_log
      (div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hAt i).det_pos _) hM_t_pos) hle
    rw [Real.log_div (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hAt i).det_pos _).ne'
      hM_t_pos.ne',
      Real.log_div (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA i).det_pos _).ne'
        hM.det_pos.ne',
      Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hAt i).det_pos _).ne'),
      Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hA i).det_pos _).ne')] at hlog_le
    simp_rw [Real.log_rpow (hAt _).det_pos, Real.log_rpow (hA _).det_pos] at hlog_le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hlog_le
    have herase : ∑ i ∈ Finset.univ.erase i₀, c i * Real.log (LinearMap.det (At i)) =
        ∑ i ∈ Finset.univ.erase i₀, c i * Real.log (LinearMap.det (A i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [At, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase] at hlog_le
    have hself : At i₀ = A i₀ + t • Δ := Function.update_self i₀ _ A
    rw [hself] at hlog_le
    dsimp only [φ]
    simp only [zero_smul, add_zero]
    linarith
  have hφ_deriv : HasDerivAt φ
      (c i₀ * LinearMap.trace ℝ (F i₀) (Δ ∘ₗ Δ)) 0 := by
    have hd1 := (hasDerivAt_log_det_add_smul (hA i₀) hΔ_symm).const_mul (c i₀)
    have hd2 := hasDerivAt_log_det_add_smul hM hK_symm
    have hsub := hd1.sub hd2
    have htr_eq : c i₀ * LinearMap.trace ℝ (F i₀) (posDefPow (hA i₀) (-1) ∘ₗ Δ) -
        LinearMap.trace ℝ E (posDefPow hM (-1) ∘ₗ K) =
        c i₀ * LinearMap.trace ℝ (F i₀) (Δ ∘ₗ Δ) := by
      have hK_tr : LinearMap.trace ℝ E (posDefPow hM (-1) ∘ₗ K) =
          c i₀ * LinearMap.trace ℝ (F i₀)
            ((B i₀ ∘ₗ posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀)) ∘ₗ Δ) := by
        dsimp only [K]
        rw [LinearMap.comp_smul, map_smul, smul_eq_mul]
        congr 1
        have hassoc1 : posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀) ∘ₗ Δ ∘ₗ B i₀ =
            (posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀) ∘ₗ Δ) ∘ₗ B i₀ := by ext x; rfl
        have hassoc2 : B i₀ ∘ₗ (posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀) ∘ₗ Δ) =
            (B i₀ ∘ₗ posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i₀)) ∘ₗ Δ := by ext y; rfl
        rw [hassoc1, LinearMap.trace_comp_comm', hassoc2]
      rw [hK_tr, ← mul_sub, ← map_sub, ← LinearMap.sub_comp]
    rwa [htr_eq] at hsub
  have htr_zero : LinearMap.trace ℝ (F i₀) (Δ ∘ₗ Δ) = 0 :=
    (mul_eq_zero.mp (hlocalMax.hasDerivAt_eq_zero hφ_deriv)).resolve_left (hc i₀).ne'
  -- For symmetric `Δ`, `trace (Δ ∘ₗ Δ) = ∑ k, (λ_k)^2 = 0` forces `Δ = 0`.
  have hΔ_zero : Δ = 0 := by
    let b := hΔ_symm.eigenvectorBasis rfl
    have hsq_sum : ∑ k : Fin (Module.finrank ℝ (F i₀)), (hΔ_symm.eigenvalues rfl k) ^ 2 = 0 := by
      rw [← htr_zero, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        real_inner_comm, LinearMap.comp_apply]
      dsimp only [b]
      rw [hΔ_symm.apply_eigenvectorBasis rfl k, map_smul, hΔ_symm.apply_eigenvectorBasis rfl k,
        smul_smul, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        (hΔ_symm.eigenvectorBasis rfl).orthonormal.1 k, one_pow, mul_one, sq]
      rfl
    have hlam0 : ∀ k, hΔ_symm.eigenvalues rfl k = 0 := fun k =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hsq_sum k (Finset.mem_univ k))
    refine b.toBasis.ext fun k => ?_
    dsimp only [b]
    rw [OrthonormalBasis.coe_toBasis, hΔ_symm.apply_eigenvectorBasis rfl k, hlam0 k]
    simp
  exact (sub_eq_zero.mp hΔ_zero).symm

/-- Reduction from a positive-definite tuple satisfying the Euler–Lagrange equations to the
higher-rank geometric Brascamp–Lieb inequality (`brascamp_lieb_geometric`). -/
private lemma brascamp_lieb_of_maximizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {A : ∀ i, F i →ₗ[ℝ] F i} (hA : ∀ i, IsPosDef (A i))
    (hM : IsPosDef (brascampLiebDatumOp B c A))
    (hEL : ∀ i, B i ∘ₗ posDefPow hM (-1) ∘ₗ LinearMap.adjoint (B i) = posDefPow (hA i) (-1))
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  let M := brascampLiebDatumOp B c A
  let B' : ∀ i, E →ₗ[ℝ] F i := fun i =>
    posDefPow (hA i) (1 / 2) ∘ₗ B i ∘ₗ posDefPow hM (-(1 / 2))
  have hB'_geom : IsGeometricBrascampLiebDatum B' c := by
    refine ⟨hc, fun i => ?_, ?_⟩
    · have hadj : LinearMap.adjoint (B' i) =
          posDefPow hM (-(1 / 2)) ∘ₗ LinearMap.adjoint (B i) ∘ₗ posDefPow (hA i) (1 / 2) := by
        dsimp only [B']
        rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
          (posDefPow_isPosDef hM (-(1 / 2))).isSymmetric.adjoint_eq,
          (posDefPow_isPosDef (hA i) (1 / 2)).isSymmetric.adjoint_eq, LinearMap.comp_assoc]
      have hM_inv : posDefPow hM (-(1 / 2)) ∘ₗ posDefPow hM (-(1 / 2)) = posDefPow hM (-1) := by
        rw [posDefPow_comp, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring]
      have hA_cancel :
          posDefPow (hA i) (1 / 2) ∘ₗ posDefPow (hA i) (-1) ∘ₗ posDefPow (hA i) (1 / 2) =
            LinearMap.id := by
        rw [← LinearMap.comp_assoc, posDefPow_comp, posDefPow_comp,
          show (1 / 2 : ℝ) + -1 + (1 / 2 : ℝ) = 0 by ring, posDefPow_zero]
      rw [hadj]
      ext x
      dsimp only [B']
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have h1 := LinearMap.congr_fun hM_inv (LinearMap.adjoint (B i) (posDefPow (hA i) (1 / 2) x))
      have h2 := LinearMap.congr_fun (hEL i) (posDefPow (hA i) (1 / 2) x)
      have h3 := LinearMap.congr_fun hA_cancel x
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 h3
      rw [h1, h2, h3]
    · have hterm : ∀ i, c i • (LinearMap.adjoint (B' i) ∘ₗ B' i) =
          posDefPow hM (-(1 / 2)) ∘ₗ (c i • (LinearMap.adjoint (B i) ∘ₗ A i ∘ₗ B i)) ∘ₗ
            posDefPow hM (-(1 / 2)) := fun i => by
        have hadj : LinearMap.adjoint (B' i) =
            posDefPow hM (-(1 / 2)) ∘ₗ LinearMap.adjoint (B i) ∘ₗ posDefPow (hA i) (1 / 2) := by
          dsimp only [B']
          rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
            (posDefPow_isPosDef hM (-(1 / 2))).isSymmetric.adjoint_eq,
            (posDefPow_isPosDef (hA i) (1 / 2)).isSymmetric.adjoint_eq, LinearMap.comp_assoc]
        have hAi : posDefPow (hA i) (1 / 2) ∘ₗ posDefPow (hA i) (1 / 2) = A i := by
          rw [posDefPow_comp, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by ring, posDefPow_one]
        rw [hadj]
        ext x
        dsimp only [B']
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
        congr 1
        have hx := LinearMap.congr_fun hAi (B i (posDefPow hM (-(1 / 2)) x))
        simp only [LinearMap.comp_apply] at hx
        rw [hx]
      simp_rw [hterm]
      have hsum :
          ∑ i, posDefPow hM (-(1 / 2)) ∘ₗ (c i • (LinearMap.adjoint (B i) ∘ₗ A i ∘ₗ B i)) ∘ₗ
            posDefPow hM (-(1 / 2)) =
          posDefPow hM (-(1 / 2)) ∘ₗ M ∘ₗ posDefPow hM (-(1 / 2)) := by
        ext x
        simp only [M, brascampLiebDatumOp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
      rw [hsum]
      have hM_one : M = posDefPow hM 1 := (posDefPow_one hM).symm
      rw [hM_one, ← LinearMap.comp_assoc, posDefPow_comp, posDefPow_comp]
      have h0 : -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 := by ring
      rw [h0, posDefPow_zero]
  let g : ∀ i, F i → ℝ≥0∞ := fun i y => f i (posDefPow (hA i) (-(1 / 2)) y)
  have hg : ∀ i, Measurable (g i) := fun i =>
    (hf i).comp (posDefPow (hA i) (-(1 / 2))).continuous_of_finiteDimensional.measurable
  have hgeom := brascamp_lieb_geometric hB'_geom hg
  have hlhs : ∫⁻ x : E, ∏ i, g i (B' i x) ^ c i =
      ENNReal.ofReal ((LinearMap.det M) ^ (1 / 2 : ℝ)) * ∫⁻ x : E, ∏ i, f i (B i x) ^ c i := by
    have hcomp_eq : ∀ x : E, ∏ i, g i (B' i x) ^ c i =
        ∏ i, f i (B i (posDefPow hM (-(1 / 2)) x)) ^ c i := fun x => by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g, B']
      simp only [LinearMap.comp_apply]
      have hcancel : posDefPow (hA i) (-(1 / 2)) ∘ₗ posDefPow (hA i) (1 / 2) = LinearMap.id := by
        rw [posDefPow_comp, neg_add_cancel, posDefPow_zero]
      have hx := LinearMap.congr_fun hcancel (B i (posDefPow hM (-(1 / 2)) x))
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx
      rw [hx]
    simp_rw [hcomp_eq]
    have hmeas_prod : Measurable (fun x : E => ∏ i, f i (B i x) ^ c i) :=
      Finset.measurable_prod Finset.univ fun i _ =>
        ((hf i).comp (B i).continuous_of_finiteDimensional.measurable).pow_const (c i)
    rw [lintegral_comp_linearMap_of_det_ne_zero (posDefPow_isPosDef hM (-(1 / 2))).det_ne_zero
      hmeas_prod, det_posDefPow hM (-(1 / 2)), ← Real.rpow_neg hM.det_pos.le, neg_neg,
      abs_of_pos (Real.rpow_pos_of_pos hM.det_pos _)]
  have hrhs : ∀ i, ∫⁻ y : F i, g i y =
      ENNReal.ofReal ((LinearMap.det (A i)) ^ (1 / 2 : ℝ)) * ∫⁻ y : F i, f i y := fun i => by
    dsimp only [g]
    rw [lintegral_comp_linearMap_of_det_ne_zero (posDefPow_isPosDef (hA i) (-(1 / 2))).det_ne_zero
      (hf i), det_posDefPow (hA i) (-(1 / 2)), ← Real.rpow_neg (hA i).det_pos.le, neg_neg,
      abs_of_pos (Real.rpow_pos_of_pos (hA i).det_pos _)]
  rw [hlhs] at hgeom
  simp_rw [hrhs] at hgeom
  have hprod_split : ∏ i, (ENNReal.ofReal ((LinearMap.det (A i)) ^ (1 / 2 : ℝ)) *
        ∫⁻ y : F i, f i y) ^ c i =
      (∏ i, (ENNReal.ofReal (LinearMap.det (A i)) ^ c i) ^ (1 / 2 : ℝ)) *
        ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
    have hfac : ∀ i, (ENNReal.ofReal ((LinearMap.det (A i)) ^ (1 / 2 : ℝ)) *
          ∫⁻ y : F i, f i y) ^ c i =
        (ENNReal.ofReal (LinearMap.det (A i)) ^ c i) ^ (1 / 2 : ℝ) *
          (∫⁻ y : F i, f i y) ^ c i := fun i => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (hc i).le,
        ← ENNReal.ofReal_rpow_of_pos (hA i).det_pos, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm (1 / 2 : ℝ) (c i)]
    simp_rw [hfac, Finset.prod_mul_distrib]
  rw [hprod_split] at hgeom
  have hM_pos : ENNReal.ofReal ((LinearMap.det M) ^ (1 / 2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM.det_pos _)).ne'
  have hM_ne_top : ENNReal.ofReal ((LinearMap.det M) ^ (1 / 2 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      ((∏ i, (ENNReal.ofReal (LinearMap.det (A i)) ^ c i) ^ (1 / 2 : ℝ)) /
        ENNReal.ofReal ((LinearMap.det M) ^ (1 / 2 : ℝ))) *
        ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hM_pos) (Or.inl hM_ne_top)).mpr
      (by rwa [mul_comm])
  have hconst_eq :
      (∏ i, (ENNReal.ofReal (LinearMap.det (A i)) ^ c i) ^ (1 / 2 : ℝ)) /
        ENNReal.ofReal ((LinearMap.det M) ^ (1 / 2 : ℝ)) =
      ((∏ i, ENNReal.ofReal (LinearMap.det (A i)) ^ c i) / ENNReal.ofReal (LinearMap.det M)) ^
        (1 / 2 : ℝ) := by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.prod_rpow_of_nonneg (by norm_num),
      ENNReal.ofReal_rpow_of_pos hM.det_pos]
  rw [hconst_eq] at hdiv
  refine hdiv.trans ?_
  gcongr
  exact le_brascampLiebGaussianConst B c A hA

end SimpleDatum

/-! ### 5. Strong Induction and Main Theorems -/

section MainTheorems

universe u₁ u₂ u₃

private lemma finrank_map_subtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (U : Submodule ℝ W) :
    Module.finrank ℝ (U.map W.subtype) = Module.finrank ℝ U :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective U)).symm

/-- Simultaneous strong induction on `n = finrank ℝ E`: the BCCT scaling and subspace conditions
imply BOTH finiteness of `brascampLiebGaussianConst B c` and the general Brascamp–Lieb inequality
for all measurable `ℝ≥0∞`-valued functions. -/
private theorem brascamp_lieb_of_bcct_aux {ι : Type u₂} [Fintype ι] (n : ℕ) :
    ∀ {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {F : ι → Type u₃} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
      [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
      (B : ∀ i, E →ₗ[ℝ] F i) (c : ι → ℝ),
      Module.finrank ℝ E = n →
      (∀ i, 0 < c i) →
      (∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ)) →
      (∀ V : Submodule ℝ E,
        (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) →
      brascampLiebGaussianConst B c < ⊤ ∧
        ∀ (f : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (f i)) →
          ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
            brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ _ _ _ F _ _ _ _ _ B c hdim hc hscale hsub
    by_cases hn0 : n = 0
    · -- Base case `finrank ℝ E = 0`: every `F i` is also `0`-dim, so `(B, c)` is geometric.
      subst hn0
      have hF0 : ∀ i, Module.finrank ℝ (F i) = 0 := fun i => by
        have h0 : ∑ j, c j * (Module.finrank ℝ (F j) : ℝ) = 0 := by simpa [hdim] using hscale
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (hc j).le (Nat.cast_nonneg _))).mp h0 i (Finset.mem_univ i)
        exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left (hc i).ne')
      have : Subsingleton E := Module.finrank_zero_iff.mp hdim
      have : ∀ i, Subsingleton (F i) := fun i => Module.finrank_zero_iff.mp (hF0 i)
      have hgeom : IsGeometricBrascampLiebDatum B c :=
        ⟨hc, fun i => LinearMap.ext fun y => Subsingleton.elim _ _,
          LinearMap.ext fun x => Subsingleton.elim _ _⟩
      have hconst1 : brascampLiebGaussianConst B c = 1 :=
        brascampLiebGaussianConst_eq_one_of_geometric hgeom
      refine ⟨by rw [hconst1]; exact ENNReal.one_lt_top, fun f hf => ?_⟩
      rw [hconst1, one_mul]
      exact brascamp_lieb_geometric hgeom hf
    · have hn_pos : 0 < Module.finrank ℝ E := hdim.symm ▸ Nat.pos_of_ne_zero hn0
      have hsurj : ∀ i, Function.Surjective (B i) := surjective_of_bcct hc hscale hsub
      by_cases hcrit : ∃ V : Submodule ℝ E, 0 < Module.finrank ℝ V ∧
          Module.finrank ℝ V < Module.finrank ℝ E ∧
          (Module.finrank ℝ V : ℝ) = ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)
      · -- Case 1: critical proper nontrivial subspace `V` — factor across `V ⊕ Vᗮ`.
        obtain ⟨V, hV_pos, hV_lt, hV_crit⟩ := hcrit
        have hV_lt_n : Module.finrank ℝ V < n := hdim ▸ hV_lt
        have hVorth_lt_n : Module.finrank ℝ Vᗮ < n := by
          have hadd := Submodule.finrank_add_finrank_orthogonal V
          omega
        -- Verify BCCT hypotheses for `restrictDatum B V` on `V`.
        have hsub₁ : ∀ U : Submodule ℝ V,
            (Module.finrank ℝ U : ℝ) ≤
              ∑ i, c i * (Module.finrank ℝ (U.map (restrictDatum B V i)) : ℝ) := fun U => by
          let U' : Submodule ℝ E := U.map V.subtype
          have hU'_dim : Module.finrank ℝ U' = Module.finrank ℝ U := finrank_map_subtype V U
          have hmap_dim : ∀ i, Module.finrank ℝ (U.map (restrictDatum B V i)) =
              Module.finrank ℝ (U'.map (B i)) := fun i => by
            have h1 : (U.map (restrictDatum B V i)).map (V.map (B i)).subtype = U'.map (B i) := by
              ext y
              simp only [Submodule.mem_map, U', Submodule.coe_subtype]
              constructor
              · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
                exact ⟨(v : E), ⟨v, hv, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
                exact ⟨restrictDatum B V i v, ⟨v, hv, rfl⟩, rfl⟩
            rw [← h1, finrank_map_subtype]
          simp_rw [hmap_dim, ← hU'_dim]
          exact hsub U'
        -- Verify BCCT hypotheses for `quotientDatum B V` on `Vᗮ`.
        have hscale₂ : ∑ i, c i * (Module.finrank ℝ (V.map (B i))ᗮ : ℝ) =
            (Module.finrank ℝ Vᗮ : ℝ) := by
          have hF_add : ∀ i, (Module.finrank ℝ (V.map (B i))ᗮ : ℝ) =
              (Module.finrank ℝ (F i) : ℝ) - (Module.finrank ℝ (V.map (B i)) : ℝ) := fun i => by
            have h1 := Submodule.finrank_add_finrank_orthogonal (V.map (B i))
            have h2 : (Module.finrank ℝ (V.map (B i)) : ℝ) +
                (Module.finrank ℝ (V.map (B i))ᗮ : ℝ) = (Module.finrank ℝ (F i) : ℝ) := by
              exact_mod_cast h1
            linarith
          have hE_add : (Module.finrank ℝ Vᗮ : ℝ) =
              (Module.finrank ℝ E : ℝ) - (Module.finrank ℝ V : ℝ) := by
            have h1 := Submodule.finrank_add_finrank_orthogonal V
            have h2 : (Module.finrank ℝ V : ℝ) + (Module.finrank ℝ Vᗮ : ℝ) =
                (Module.finrank ℝ E : ℝ) := by exact_mod_cast h1
            linarith
          simp_rw [hF_add, mul_sub, Finset.sum_sub_distrib, hscale, ← hV_crit, hE_add]
        have hsub₂ : ∀ U : Submodule ℝ Vᗮ,
            (Module.finrank ℝ U : ℝ) ≤
              ∑ i, c i * (Module.finrank ℝ (U.map (quotientDatum B V i)) : ℝ) := fun U => by
          let U' : Submodule ℝ E := V ⊔ U.map Vᗮ.subtype
          have hdisj : V ⊓ U.map Vᗮ.subtype = ⊥ := by
            rw [Submodule.eq_bot_iff]
            rintro x ⟨hxV, ⟨u, _, rfl⟩⟩
            exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxV u.2)
          have hU'_dim : Module.finrank ℝ U' = Module.finrank ℝ V + Module.finrank ℝ U := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (U.map Vᗮ.subtype)
            rw [hdisj, finrank_bot, add_zero, finrank_map_subtype] at h1
            exact h1
          have hmap_dim : ∀ i, Module.finrank ℝ (U'.map (B i)) =
              Module.finrank ℝ (V.map (B i)) +
                Module.finrank ℝ (U.map (quotientDatum B V i)) := fun i => by
            let Wi := V.map (B i)
            have hsup : U'.map (B i) = Wi ⊔ (U.map (quotientDatum B V i)).map Wiᗮ.subtype := by
              ext y
              simp only [U', Wi, Submodule.map_sup, Submodule.mem_sup, Submodule.mem_map,
                Submodule.coe_subtype]
              constructor
              · rintro ⟨w, hw, z, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
                refine ⟨w + ((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i),
                  Submodule.add_mem _ hw ((V.map (B i)).orthogonalProjectionOnto _).2,
                  (quotientDatum B V i u : F i), ⟨quotientDatum B V i u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
                rw [add_assoc]
                congr 1
                exact coe_orthogonalProjectionOnto_add_orthogonal (V.map (B i)) (B i (u : E))
              · rintro ⟨w, hw, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
                refine ⟨w - ((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i),
                  Submodule.sub_mem _ hw ((V.map (B i)).orthogonalProjectionOnto _).2,
                  B i (u : E), ⟨(u : E), ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
                have hadd := coe_orthogonalProjectionOnto_add_orthogonal (V.map (B i)) (B i (u : E))
                change w - ((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i) +
                  B i (u : E) = w + ((V.map (B i))ᗮ.orthogonalProjectionOnto (B i (u : E)) : F i)
                calc
                  w - ((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i) + B i (u : E)
                      = w - ((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i) +
                        (((V.map (B i)).orthogonalProjectionOnto (B i (u : E)) : F i) +
                          ((V.map (B i))ᗮ.orthogonalProjectionOnto (B i (u : E)) : F i)) :=
                        congrArg _ hadd.symm
                  _ = w + ((V.map (B i))ᗮ.orthogonalProjectionOnto (B i (u : E)) : F i) := by abel
            have hdisjW : Wi ⊓ (U.map (quotientDatum B V i)).map Wiᗮ.subtype = ⊥ := by
              rw [Submodule.eq_bot_iff]
              rintro y ⟨hyW, ⟨z, _, rfl⟩⟩
              exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hyW z.2)
            rw [hsup]
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wi
              ((U.map (quotientDatum B V i)).map Wiᗮ.subtype)
            rw [hdisjW, finrank_bot, add_zero, finrank_map_subtype] at h1
            exact h1
          have hsubU' := hsub U'
          rw [hU'_dim, Nat.cast_add] at hsubU'
          simp_rw [hmap_dim, Nat.cast_add, mul_add, Finset.sum_add_distrib, ← hV_crit] at hsubU'
          linarith
        -- Apply strong induction hypotheses on `V` and `Vᗮ`.
        obtain ⟨hfin₁, hBL₁⟩ := ih (Module.finrank ℝ V) hV_lt_n
          (restrictDatum B V) c rfl hc hV_crit.symm hsub₁
        obtain ⟨hfin₂, hBL₂⟩ := ih (Module.finrank ℝ Vᗮ) hVorth_lt_n
          (quotientDatum B V) c rfl hc hscale₂ hsub₂
        have hBL_prod : ∀ (f : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (f i)) →
            ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
              (brascampLiebGaussianConst (restrictDatum B V) c *
                brascampLiebGaussianConst (quotientDatum B V) c) *
                ∏ i, (∫⁻ y : F i, f i y) ^ c i := fun f hf =>
          lintegral_prod_rpow_le_of_subspace_split V hBL₁ hBL₂ hf
        have hconst_le : brascampLiebGaussianConst B c ≤
            brascampLiebGaussianConst (restrictDatum B V) c *
              brascampLiebGaussianConst (quotientDatum B V) c :=
          brascampLiebGaussianConst_le hc hBL_prod
        have hconst_ge : brascampLiebGaussianConst (restrictDatum B V) c *
              brascampLiebGaussianConst (quotientDatum B V) c ≤
            brascampLiebGaussianConst B c :=
          brascampLiebGaussianConst_mul_le_of_critical hc V hV_crit
        have hfin : brascampLiebGaussianConst B c < ⊤ :=
          hconst_le.trans_lt (ENNReal.mul_lt_top hfin₁ hfin₂)
        exact ⟨hfin, fun f hf => (hBL_prod f hf).trans (by gcongr)⟩
      · -- Case 2: simple datum — no proper nontrivial critical subspace.
        push Not at hcrit
        have hstrict : ∀ V : Submodule ℝ E, 0 < Module.finrank ℝ V →
            Module.finrank ℝ V < Module.finrank ℝ E →
            (Module.finrank ℝ V : ℝ) < ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ) :=
          fun V hV_pos hV_lt => lt_of_le_of_ne (hsub V) (hcrit V hV_pos hV_lt)
        obtain ⟨hfin, A, hA, hM, hmax⟩ :=
          brascampLiebGaussianConst_lt_top_and_maximizer_of_simple hc hn_pos hscale hsurj hstrict
        have hEL := fun i => euler_lagrange_of_maximizer hc hA hM hmax i
        exact ⟨hfin, fun f hf => brascamp_lieb_of_maximizer hc hA hM hEL hf⟩

/-- **Bennett–Carbery–Christ–Tao (2008) finiteness characterization:** for positive weights
`c i > 0`, the Gaussian Brascamp–Lieb constant `brascampLiebGaussianConst B c` is finite if and
only if the scaling identity `∑ i, c i * dim (F i) = dim E` and the subspace condition
`∀ V ≤ E, dim V ≤ ∑ i, c i * dim (V.map (B i))` both hold. -/
theorem brascampLiebGaussianConst_lt_top_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    brascampLiebGaussianConst B c < ⊤ ↔
      (∑ i, c i * (Module.finrank ℝ (F i) : ℝ) = (Module.finrank ℝ E : ℝ)) ∧
      (∀ V : Submodule ℝ E,
        (Module.finrank ℝ V : ℝ) ≤ ∑ i, c i * (Module.finrank ℝ (V.map (B i)) : ℝ)) := by
  constructor
  · intro hfin
    exact ⟨sum_mul_finrank_of_brascampLiebGaussianConst_lt_top hfin,
      finrank_le_sum_map_of_brascampLiebGaussianConst_lt_top hfin⟩
  · rintro ⟨hscale, hsub⟩
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let _ : ∀ i, MeasurableSpace (F i) := fun i => borel (F i)
    have : ∀ i, BorelSpace (F i) := fun _ => ⟨rfl⟩
    exact (brascamp_lieb_of_bcct_aux (Module.finrank ℝ E) B c rfl hc hscale hsub).1

/-- **General (higher-rank, non-geometric) Brascamp–Lieb inequality (Lieb 1990; BCCT 2008):**
for any linear maps `B i : E →ₗ[ℝ] F i` and weights `c i > 0` with finite Gaussian constant
`brascampLiebGaussianConst B c < ⊤`, every family of measurable functions `f i : F i → ℝ≥0∞`
satisfies
$$\int_E \prod_i f_i(B_i x)^{c_i}\,dx
  \le \mathrm{BL}_g(\mathbf{B}, \mathbf{c}) \prod_i \left(\int_{F_i} f_i(y)\,dy\right)^{c_i}.$$ -/
theorem brascamp_lieb
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hfin : brascampLiebGaussianConst B c < ⊤)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  obtain ⟨hscale, hsub⟩ := (brascampLiebGaussianConst_lt_top_iff hc).mp hfin
  exact (brascamp_lieb_of_bcct_aux (Module.finrank ℝ E) B c rfl hc hscale hsub).2 f hf

/-- **General Brascamp–Lieb inequality for surjective maps (finite or infinite constant):**
assuming only `c i > 0` and `∀ i, Function.Surjective (B i)`, the Brascamp–Lieb inequality
holds with constant `brascampLiebGaussianConst B c : ℝ≥0∞` for all measurable `f i : F i → ℝ≥0∞`,
whether `brascampLiebGaussianConst B c` is finite or `⊤`. -/
theorem brascamp_lieb_of_surjective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hsurj : ∀ i, Function.Surjective (B i))
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤
      brascampLiebGaussianConst B c * ∏ i, (∫⁻ y : F i, f i y) ^ c i := by
  by_cases hfin : brascampLiebGaussianConst B c < ⊤
  · exact brascamp_lieb hc hfin hf
  · have htop : brascampLiebGaussianConst B c = ⊤ := top_unique (not_lt.mp hfin)
    by_cases hprod0 : ∏ i, (∫⁻ y : F i, f i y) ^ c i = 0
    · obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hint0 : ∫⁻ y : F i₀, f i₀ y = 0 := by
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (hc i₀).le).ne' hi₀
      have hae0 : f i₀ =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hf i₀)).mp hint0
      have hnull : volume {y : F i₀ | f i₀ y ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae0
      have hpre_null : volume (B i₀ ⁻¹' {y : F i₀ | f i₀ y ≠ 0}) = 0 :=
        measure_preimage_null_of_surjective (hsurj i₀) hnull
      have hae_prod : (fun x : E => ∏ i, f i (B i x) ^ c i) =ᵐ[volume] (fun _ => 0) := by
        filter_upwards [compl_mem_ae_iff.mpr hpre_null] with x hx
        have hfx : f i₀ (B i₀ x) = 0 := by
          by_contra hne; exact hx hne
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by rw [hfx, ENNReal.zero_rpow_of_pos (hc i₀)])
      rw [lintegral_congr_ae hae_prod, lintegral_zero]
      exact zero_le
    · rw [htop, ENNReal.top_mul hprod0]
      exact le_top

end MainTheorems

end

end ConvexGeom


