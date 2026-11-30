/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Asymptotic.JohnPosition
public import ConvexGeom.Metric.Projection
public import ConvexGeom.Polytope.Combinatorial

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fritz John's Theorem and the Symmetric Löwner Ellipsoid

This module establishes the necessity, sufficiency, and uniqueness characterization of John's
position, the Dvoretzky–Rogers lemma, Fritz John's sandwich theorems (general and
origin-symmetric), and the existence and uniqueness of the minimal-volume enclosing (Löwner)
ellipsoid for origin-symmetric convex bodies.

## Main statements

* `ConvexGeom.john_decomposition_of_john_position`,
  `ConvexGeom.isJohnPosition_of_john_decomposition`,
  `ConvexGeom.isJohnPosition_iff_john_decomposition`,
  `ConvexGeom.eq_closedBall_of_isJohnPosition_of_det_eq_one`: full necessity, sufficiency, and
  uniqueness characterization of John's position.
* `ConvexGeom.dvoretzky_rogers_lemma`: Dvoretzky–Rogers orthonormal sequence in John's position.
* `ConvexGeom.john_theorem`, `ConvexGeom.john_theorem_symmetric`: Fritz John's sandwich theorems
  (`B₁ ⊆ A(K) ⊆ d • B₁` and `B₁ ⊆ T(K) ⊆ √d • B₁`).
* `ConvexGeom.isLoewnerPosition_of_polar_isJohnPosition`,
  `ConvexGeom.eq_closedBall_of_isLoewnerPosition_of_det_eq_one`,
  `ConvexGeom.loewner_theorem_symmetric`: existence, enclosing-ellipsoid minimality, and
  uniqueness of the Löwner ellipsoid for **origin-symmetric** convex bodies (note that
  `eq_closedBall_of_isLoewnerPosition_of_det_eq_one` additionally assumes that `polarBody K` is in
  John's position).

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 3–4.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 2.
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Pointwise ENNReal Topology

namespace ConvexGeom

public section

/-! ### 4. Fritz John's Theorem and Löwner's Theorem -/

section FritzJohn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper: every continuous linear functional `f₁ : (E →L[ℝ] E) →L[ℝ] ℝ` is represented on
rank-one operators `u ⊗ u` and on `id` by a symmetric operator `H : E →ₗ[ℝ] E`:
`f₁ (u ⊗ u) = ⟪H u, u⟫` and `f₁ id = trace H`. -/
private lemma exists_symmetric_representing_clm [FiniteDimensional ℝ E]
    (f₁ : (E →L[ℝ] E) →L[ℝ] ℝ) :
    ∃ H : E →ₗ[ℝ] E, H.IsSymmetric ∧
      (∀ u : E, f₁ (InnerProductSpace.rankOne ℝ u u) = ⟪H u, u⟫) ∧
      f₁ (ContinuousLinearMap.id ℝ E) = LinearMap.trace ℝ E H := by
  let b := stdOrthonormalBasis ℝ E
  let a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => (f₁ (InnerProductSpace.rankOne ℝ (b i) (b j)) +
      f₁ (InnerProductSpace.rankOne ℝ (b j) (b i))) / 2
  let H : E →ₗ[ℝ] E :=
    Matrix.toLin b.toBasis b.toBasis (Matrix.of a)
  have hH_entry : ∀ i j, ⟪H (b j), b i⟫ = a i j := fun i j => by
    change ⟪Matrix.toLin b.toBasis b.toBasis (Matrix.of a) (b.toBasis j), b i⟫ = a i j
    rw [Matrix.toLin_self, sum_inner]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, RCLike.conj_to_real, OrthonormalBasis.coe_toBasis,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      rfl
    · intro k _ hki
      rw [inner_smul_left, RCLike.conj_to_real, OrthonormalBasis.coe_toBasis,
        b.orthonormal.2 hki, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hH_symm : H.IsSymmetric := by
    intro x y
    have hinner : ∀ u v : E, ⟪H u, v⟫ = ∑ i, ∑ j, ⟪b i, v⟫ * ⟪b j, u⟫ * a i j := fun u v => by
      have hu := (b.sum_repr' u).symm
      have hv := (b.sum_repr' v).symm
      conv_lhs => rw [hu, hv]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH_entry i j]; ring
    rw [hinner x y, real_inner_comm (H y) x, hinner y x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ha : a i j = a j i := by dsimp only [a]; ring
    rw [ha]; ring
  have hH_rankOne : ∀ u : E, f₁ (InnerProductSpace.rankOne ℝ u u) = ⟪H u, u⟫ := fun u => by
    have hu : InnerProductSpace.rankOne ℝ u u =
        ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) • InnerProductSpace.rankOne ℝ (b i) (b j) := by
      ext x
      simp only [InnerProductSpace.rankOne_apply, sum_apply, smul_apply]
      have hxu : ⟪u, x⟫ = ∑ j, ⟪b j, u⟫ * ⟪b j, x⟫ := by
        simpa [real_inner_comm] using (b.sum_inner_mul_inner u x).symm
      have hu_exp := (b.sum_repr' u).symm
      rw [hxu]
      conv_lhs => rw [hu_exp]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      have hju : ⟪b j, ∑ k, ⟪b k, u⟫ • b k⟫ = ⟪b j, u⟫ := by rw [← hu_exp]
      rw [hju]
      ring
    have hf : f₁ (InnerProductSpace.rankOne ℝ u u) =
        ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b i) (b j)) := by
      rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have hsym_sum :
        ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b i) (b j)) =
          ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * a i j := by
      have hswap :
          ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b i) (b j)) =
            ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b j) (b i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hdouble :
          2 * ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * a i j =
            (∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b i) (b j))) +
              (∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * f₁ (InnerProductSpace.rankOne ℝ (b j) (b i))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [a]; ring
      linarith
    have hinner : ⟪H u, u⟫ = ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, u⟫) * a i j := by
      have hu_exp := (b.sum_repr' u).symm
      conv_lhs => rw [hu_exp]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH_entry i j]; ring
    rw [hf, hsym_sum, hinner]
  have hH_trace : f₁ (ContinuousLinearMap.id ℝ E) = LinearMap.trace ℝ E H := by
    have hid : ContinuousLinearMap.id ℝ E = ∑ i, InnerProductSpace.rankOne ℝ (b i) (b i) := by
      ext x
      simp only [ContinuousLinearMap.id_apply, sum_apply, InnerProductSpace.rankOne_apply]
      exact (b.sum_repr' x).symm
    rw [hid, map_sum, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
      LinearMap.toMatrix_toLin, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, a]
  exact ⟨H, hH_symm, hH_rankOne, hH_trace⟩

/-- Perturbation step for Fritz John's theorem: if `closedBall 0 1 ⊆ K`, `H'` is symmetric with
strictly positive trace, and `⟪H' u, u⟫ + ⟪v, u⟫ < 0` on all unit contact points
`u ∈ sphere 0 1` with `supportFn K u = 1`, then some small perturbation `(id + ε H')(B₁) + ε v`
stays inside `K` and has determinant strictly exceeding `1`. -/
private lemma exists_inscribed_det_gt_one_of_neg_on_contact [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hB : closedBall (0 : E) 1 ⊆ (K : Set E))
    {H' : E →ₗ[ℝ] E} (hH'_symm : H'.IsSymmetric) (hH'_trace : 0 < LinearMap.trace ℝ E H')
    (v : E)
    (hH'_neg : ∀ u : E, ‖u‖ = 1 → supportFn K u = 1 → ⟪H' u, u⟫ + ⟪v, u⟫ < 0) :
    ∃ (A : E →ₗ[ℝ] E) (b : E),
      (fun x => A x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E) ∧
      1 < |LinearMap.det A| := by
  have hsup_ge_one : ∀ w : E, ‖w‖ = 1 → 1 ≤ supportFn K w := fun w hw => by
    have hwK : w ∈ (K : Set E) := hB (by rw [mem_closedBall_zero_iff, hw])
    have h1 := inner_le_supportFn hwK w
    rwa [real_inner_self_eq_norm_sq, hw, one_pow] at h1
  let C : Set E := {u : E | ‖u‖ = 1 ∧ supportFn K u = 1}
  have hC_compact : IsCompact C := by
    have hsub : C ⊆ sphere (0 : E) 1 := fun u hu => by rw [mem_sphere_zero_iff_norm]; exact hu.1
    have hclosed : IsClosed C :=
      (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_eq (continuous_supportFn K) continuous_const)
    exact (isCompact_sphere (0 : E) 1).of_isClosed_subset hclosed hsub
  let g : E → ℝ := fun w => ⟪H' w, w⟫ + ⟪v, w⟫
  have hg_cont : Continuous g :=
    ((H'.toContinuousLinearMap.continuous.inner continuous_id).add
      (continuous_const.inner continuous_id))
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, g u ≤ -2 * δ := by
    by_cases hCne : C.Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := hC_compact.exists_isMaxOn hCne hg_cont.continuousOn
      have hlt0 : g u₀ < 0 := hH'_neg u₀ hu₀.1 hu₀.2
      refine ⟨-g u₀ / 2, by linarith, fun u hu => ?_⟩
      have hle : g u ≤ g u₀ := hmax hu
      linarith
    · refine ⟨1, one_pos, fun u hu => False.elim (hCne ⟨u, hu⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_C⟩ := hδ_ex
  let Sbad : Set E := {w : E | w ∈ sphere (0 : E) 1 ∧ -δ ≤ g w}
  have hSbad_compact : IsCompact Sbad :=
    (isCompact_sphere (0 : E) 1).of_isClosed_subset
      (isClosed_sphere.inter (isClosed_le continuous_const hg_cont))
      (fun _ hw => hw.1)
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ Sbad, 1 + η ≤ supportFn K w := by
    by_cases hne : Sbad.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ :=
        hSbad_compact.exists_isMinOn hne (continuous_supportFn K).continuousOn
      have hw0_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀.1
      have hw0_notC : w₀ ∉ C := fun hC => by linarith [hδ_C w₀ hC, hw₀.2]
      have hgt1 : 1 < supportFn K w₀ :=
        lt_of_le_of_ne (hsup_ge_one w₀ hw0_norm) fun heq => hw0_notC ⟨hw0_norm, heq.symm⟩
      refine ⟨supportFn K w₀ - 1, sub_pos.mpr hgt1, fun w hw => ?_⟩
      have hle : supportFn K w₀ ≤ supportFn K w := hmin hw
      linarith
    · refine ⟨1, one_pos, fun w hw => False.elim (hne ⟨w, hw⟩)⟩
  obtain ⟨η, hη_pos, hη_bad⟩ := hη_ex
  obtain ⟨ε₀, hε₀_pos, hdet_gt⟩ := exists_det_id_add_smul_gt_one hH'_symm hH'_trace
  set M_op : ℝ := ‖H'.toContinuousLinearMap‖
  have hM_nn : 0 ≤ M_op := norm_nonneg _
  set B_lin : ℝ := M_op + ‖v‖ + 1
  have hB_pos : 0 < B_lin := by positivity
  set ε : ℝ := min (ε₀ / 2) (min (η / B_lin) (min (δ / (M_op ^ 2 + 1)) (1 / (2 * (M_op + 1)))))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hε₀_pos) (lt_min (div_pos hη_pos hB_pos)
      (lt_min (div_pos hδ_pos (by positivity)) (by positivity)))
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  have hε_le_η : ε ≤ η / B_lin := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_δ : ε ≤ δ / (M_op ^ 2 + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_le_half : ε ≤ 1 / (2 * (M_op + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let Aε : E →ₗ[ℝ] E := LinearMap.id + ε • H'
  have hdet1 : 1 < LinearMap.det Aε := hdet_gt ε hε_pos hε_lt_ε₀
  refine ⟨Aε, ε • v, ?_, hdet1.trans_le (le_abs_self _)⟩
  rintro _ ⟨x, hx, rfl⟩
  change Aε x + ε • v ∈ K
  rw [mem_iff_forall_norm_le_one_inner_le_supportFn]
  intro w _
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let w₁ : E := ‖w‖⁻¹ • w
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn_pos),
        inv_mul_cancel₀ hwn_pos.ne']
    have hw_eq : w = ‖w‖ • w₁ := by
      dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ hwn_pos.ne', one_smul]
    rw [hw_eq, inner_smul_right, supportFn_smul K hwn_pos.le w₁]
    refine mul_le_mul_of_nonneg_left ?_ hwn_pos.le
    have hstep : ⟪Aε x + ε • v, w₁⟫ ≤ ‖Aε w₁‖ + ε * ⟪v, w₁⟫ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hsym_id : Aε.IsSymmetric := by
        intro a b
        simp only [Aε, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
          inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        rw [hH'_symm a b]
      rw [hsym_id x w₁]
      have hcs := real_inner_le_norm x (Aε w₁)
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have h1 : ⟪x, Aε w₁⟫ ≤ ‖Aε w₁‖ :=
        hcs.trans ((mul_le_mul_of_nonneg_right hx1 (norm_nonneg (Aε w₁))).trans_eq (one_mul _))
      linarith
    refine hstep.trans ?_
    by_cases hbad : -δ ≤ g w₁
    · have hw₁_bad : w₁ ∈ Sbad := ⟨mem_sphere_zero_iff_norm.mpr hw₁_norm, hbad⟩
      have hsup_w₁ : 1 + η ≤ supportFn K w₁ := hη_bad w₁ hw₁_bad
      have hnorm_le : ‖Aε w₁‖ ≤ 1 + ε * M_op := by
        change ‖w₁ + ε • H' w₁‖ ≤ 1 + ε * M_op
        calc
          ‖w₁ + ε • H' w₁‖ ≤ ‖w₁‖ + ‖ε • H' w₁‖ := norm_add_le _ _
          _ = 1 + ε * ‖H' w₁‖ := by
              rw [hw₁_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          _ ≤ 1 + ε * (M_op * ‖w₁‖) := by
              gcongr; exact H'.toContinuousLinearMap.le_opNorm w₁
          _ = 1 + ε * M_op := by rw [hw₁_norm, mul_one]
      have hv_le : ⟪v, w₁⟫ ≤ ‖v‖ := by
        calc
          ⟪v, w₁⟫ ≤ ‖v‖ * ‖w₁‖ := real_inner_le_norm v w₁
          _ = ‖v‖ := by rw [hw₁_norm, mul_one]
      have hεB : ε * B_lin ≤ η := (le_div_iff₀ hB_pos).mp hε_le_η
      have hlin : ε * M_op + ε * ⟪v, w₁⟫ ≤ ε * B_lin := by
        have h1 : ε * ⟪v, w₁⟫ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_left hv_le hε_pos.le
        have h2 : ε * (M_op + ‖v‖) ≤ ε * (M_op + ‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        dsimp only [B_lin]; linarith
      linarith
    · push Not at hbad
      have hH'w_le : ‖H' w₁‖ ≤ M_op := by
        simpa [hw₁_norm] using H'.toContinuousLinearMap.le_opNorm w₁
      have hsq_exp : ‖Aε w₁‖ ^ 2 ≤ 1 + 2 * ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2 := by
        change ‖w₁ + ε • H' w₁‖ ^ 2 ≤ _
        rw [norm_add_sq_real, hw₁_norm, one_pow, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos, mul_pow, inner_smul_right, real_inner_comm w₁ (H' w₁)]
        have hsq_le : ε ^ 2 * ‖H' w₁‖ ^ 2 ≤ ε ^ 2 * M_op ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hH'w_le 2) (sq_nonneg ε)
        linarith
      have hinner_ge : -M_op ≤ ⟪H' w₁, w₁⟫ := by
        have h := abs_real_inner_le_norm (H' w₁) w₁
        rw [hw₁_norm, mul_one] at h
        linarith [(abs_le.mp h).1]
      set rhs : ℝ := 1 + ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2 / 2
      have hrhs_nn : 0 ≤ rhs := by
        have h1 : ε * (M_op + 1) ≤ 1 / 2 := by
          have hpos : 0 < 2 * (M_op + 1) := by positivity
          have := (le_div_iff₀ hpos).mp hε_le_half
          linarith
        have h2 : -(ε * M_op) ≤ ε * ⟪H' w₁, w₁⟫ := by
          have := mul_le_mul_of_nonneg_left hinner_ge hε_pos.le
          linarith
        have h3 : ε * M_op ≤ ε * (M_op + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        have h4 : 0 ≤ ε ^ 2 * M_op ^ 2 / 2 := by positivity
        dsimp only [rhs]; linarith
      have hnorm_le_rhs : ‖Aε w₁‖ ≤ rhs := by
        have hrhs_sq : 1 + 2 * ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2 ≤ rhs ^ 2 := by
          have hmagic : rhs ^ 2 - (1 + 2 * ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2) =
              (ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2 / 2) ^ 2 := by
            dsimp only [rhs]; ring
          have hsq_nn : 0 ≤ (ε * ⟪H' w₁, w₁⟫ + ε ^ 2 * M_op ^ 2 / 2) ^ 2 := sq_nonneg _
          linarith
        have hsq_le : ‖Aε w₁‖ ^ 2 ≤ rhs ^ 2 := hsq_exp.trans hrhs_sq
        exact (le_abs_self (‖Aε w₁‖)).trans ((sq_le_sq.mp hsq_le).trans_eq (abs_of_nonneg hrhs_nn))
      have hεM2 : ε * (M_op ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hε_le_δ
      have hsum_le1 : rhs + ε * ⟪v, w₁⟫ ≤ 1 := by
        have h1 : ε * g w₁ ≤ ε * (-δ) := mul_le_mul_of_nonneg_left hbad.le hε_pos.le
        have h2 : ε ^ 2 * M_op ^ 2 ≤ ε * (ε * (M_op ^ 2 + 1)) := by
          have hle : M_op ^ 2 ≤ M_op ^ 2 + 1 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ε)
          linarith
        have h3 : ε * (ε * (M_op ^ 2 + 1)) ≤ ε * δ :=
          mul_le_mul_of_nonneg_left hεM2 hε_pos.le
        have h4 : 0 ≤ ε ^ 2 * M_op ^ 2 := by positivity
        have hg_eq : ⟪H' w₁, w₁⟫ + ⟪v, w₁⟫ = g w₁ := rfl
        have h5 : ε * ⟪H' w₁, w₁⟫ + ε * ⟪v, w₁⟫ = ε * g w₁ := by rw [← mul_add, hg_eq]
        dsimp only [rhs]
        linarith
      have hsup := hsup_ge_one w₁ hw₁_norm
      linarith

/-- Hahn–Banach separation step for Fritz John's theorem: in John's position, the pair
`(d⁻¹ • id, 0)` lies in the convex hull of `(u ⊗ u, u)` over all unit contact points `u`. -/
private lemma target_mem_convexHull_contact [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E)) :
    (((Module.finrank ℝ E : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E, (0 : E)) : (E →L[ℝ] E) × E) ∈
      convexHull ℝ ((fun u : E => (InnerProductSpace.rankOne ℝ u u, u)) ''
        {u : E | ‖u‖ = 1 ∧ supportFn K u = 1}) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let C : Set E := {u : E | ‖u‖ = 1 ∧ supportFn K u = 1}
  have hC_compact : IsCompact C := by
    have hsub : C ⊆ sphere (0 : E) 1 := fun u hu => by rw [mem_sphere_zero_iff_norm]; exact hu.1
    have hclosed : IsClosed C :=
      (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_eq (continuous_supportFn K) continuous_const)
    exact (isCompact_sphere (0 : E) 1).of_isClosed_subset hclosed hsub
  let φ : E → (E →L[ℝ] E) × E := fun u => (InnerProductSpace.rankOne ℝ u u, u)
  have hφ_cont : Continuous φ :=
    ((InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id).prodMk continuous_id
  let M : Set ((E →L[ℝ] E) × E) := φ '' C
  have hconvM_compact : IsCompact (convexHull ℝ M) :=
    isCompact_convexHull_of_isCompact (hC_compact.image hφ_cont)
  let target : (E →L[ℝ] E) × E := ((d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E, 0)
  by_contra hnot
  obtain ⟨f, s, hMs, hst⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ M) hconvM_compact.isClosed hnot
  let f₁ : (E →L[ℝ] E) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (E →L[ℝ] E) E)
  let f₂ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ (E →L[ℝ] E) E)
  obtain ⟨H, hH_symm, hH_rankOne, hH_trace⟩ := exists_symmetric_representing_clm f₁
  let v : E := (InnerProductSpace.toDual ℝ E).symm f₂
  have hv : ∀ w : E, f₂ w = ⟪v, w⟫ := fun w => by
    dsimp only [v]; rw [InnerProductSpace.toDual_symm_apply]
  have hf_split : ∀ (A : E →L[ℝ] E) (w : E), f (A, w) = f₁ A + f₂ w := fun A w => by
    have hpair : (A, w) = ContinuousLinearMap.inl ℝ (E →L[ℝ] E) E A +
        ContinuousLinearMap.inr ℝ (E →L[ℝ] E) E w := by ext <;> simp
    rw [hpair, map_add]; rfl
  have hf_u : ∀ u : E, f (φ u) = ⟪H u, u⟫ + ⟪v, u⟫ := fun u => by
    rw [hf_split, hH_rankOne, hv]
  have hf_target : f target = (d : ℝ)⁻¹ * LinearMap.trace ℝ E H := by
    dsimp only [target]
    rw [hf_split, map_smul, map_zero, add_zero, smul_eq_mul, hH_trace]
  let H' : E →ₗ[ℝ] E := H - s • LinearMap.id
  have hH'_symm : H'.IsSymmetric := by
    intro x y
    simp only [H', LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hH_symm x y]
  have hH'_trace : 0 < LinearMap.trace ℝ E H' := by
    simp only [H', map_sub, map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [hf_target] at hst
    have h1 : s * (d : ℝ) < LinearMap.trace ℝ E H := by
      have := mul_lt_mul_of_pos_left hst hd_pos
      rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at this
      linarith
    linarith
  have hH'_neg_C : ∀ u : E, ‖u‖ = 1 → supportFn K u = 1 → ⟪H' u, u⟫ + ⟪v, u⟫ < 0 :=
    fun u hu1 hu2 => by
      have h1 : f (φ u) < s := hMs (φ u) (subset_convexHull ℝ M ⟨u, ⟨hu1, hu2⟩, rfl⟩)
      rw [hf_u u] at h1
      have hval : ⟪H' u, u⟫ = ⟪H u, u⟫ - s := by
        simp only [H', LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hu1, one_pow, mul_one]
      linarith
  obtain ⟨A, b, hsubK, hlt1⟩ :=
    exists_inscribed_det_gt_one_of_neg_on_contact K hJ.1 hH'_symm hH'_trace v hH'_neg_C
  have hle1 := hJ.2 A b hsubK
  linarith

/-- **John's Decomposition of the Identity (Ball, Lecture 3):**
if `K : ConvexBody E` is in John's position in dimension `d = finrank ℝ E ≥ 1`, then there exist
finitely many contact points `u : Fin m → E` (with `u i ∈ sphere 0 1` and `supportFn K (u i) = 1`)
and strictly positive weights `c : Fin m → ℝ` satisfying:
1. `IsJohnDecomposition u c` (`∑ i, c i • (u i ⊗ u i) = id`),
2. `∑ i, c i • u i = 0`. -/
theorem john_decomposition_of_john_position [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E)) :
    ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
      IsJohnDecomposition u c ∧
      (∑ i, c i • u i = 0) ∧
      (∀ i, supportFn K (u i) = 1) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let C : Set E := {u : E | ‖u‖ = 1 ∧ supportFn K u = 1}
  let φ : E → (E →L[ℝ] E) × E := fun u => (InnerProductSpace.rankOne ℝ u u, u)
  let M : Set ((E →L[ℝ] E) × E) := φ '' C
  let target : (E →L[ℝ] E) × E := ((d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E, 0)
  have htarget : target ∈ convexHull ℝ M := target_mem_convexHull_contact K hJ
  rw [convexHull_eq_union] at htarget
  rcases Set.mem_iUnion.mp htarget with ⟨t, ht⟩
  rcases Set.mem_iUnion.mp ht with ⟨htM, hmem⟩
  rcases Set.mem_iUnion.mp hmem with ⟨_, hmem_t⟩
  rw [Finset.convexHull_eq] at hmem_t
  rcases hmem_t with ⟨w, hw_nn, hw_sum, hw_comb⟩
  classical
  let s : Finset ((E →L[ℝ] E) × E) := t.filter (fun p => 0 < w p)
  have hsum_s : ∑ p ∈ s, w p • p = target := by
    rw [← hw_comb, Finset.centerMass_eq_of_sum_1 t id hw_sum]
    refine Finset.sum_subset (Finset.filter_subset _ t) fun p hp hnot => ?_
    have hw0 : w p = 0 := le_antisymm (not_lt.mp (by simpa [s, hp] using hnot)) (hw_nn p hp)
    simp [hw0]
  have hs_sub : (s : Set ((E →L[ℝ] E) × E)) ⊆ M :=
    (Finset.coe_subset.mpr (Finset.filter_subset _ t)).trans htM
  have hex_u : ∀ p : s, ∃ u : E, u ∈ C ∧ φ u = p.1 := fun p => hs_sub p.2
  choose u₀ hu₀_C hu₀_eq using hex_u
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let u : Fin (Fintype.card s) → E := fun i => u₀ (e i)
  let c : Fin (Fintype.card s) → ℝ := fun i => (d : ℝ) * w (e i).1
  refine ⟨Fintype.card s, u, c, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; exact (hu₀_C (e i)).1
  · intro i
    have hwi : 0 < w (e i).1 := (Finset.mem_filter.mp (e i).2).2
    exact mul_pos hd_pos hwi
  · have h1 := congrArg Prod.fst hsum_s
    simp only [Prod.fst_sum, Prod.smul_fst, target] at h1
    have h1_fin : ∑ i : Fin (Fintype.card s),
        w (e i).1 • InnerProductSpace.rankOne ℝ (u i) (u i) =
        (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E := by
      have hsum_coe : ∑ p : s, w p.1 • p.1.1 = (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E := by
        rw [← h1]
        exact Finset.sum_coe_sort s (fun p => w p • p.1)
      rw [← hsum_coe, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfst := congrArg Prod.fst (hu₀_eq (e i))
      dsimp only [φ, u] at hfst ⊢
      rw [hfst]
    ext x
    have hx := congrArg (fun L : E →L[ℝ] E => (d : ℝ) • L x) h1_fin
    simp only [sum_apply, smul_apply, ContinuousLinearMap.id_apply, Finset.smul_sum, smul_smul,
      mul_inv_cancel₀ hd_pos.ne', one_smul] at hx
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply,
      InnerProductSpace.rankOne_apply, real_inner_comm, c, smul_smul] using hx
  · have h2 := congrArg Prod.snd hsum_s
    simp only [Prod.snd_sum, Prod.smul_snd, target] at h2
    have h2_fin : ∑ i : Fin (Fintype.card s), w (e i).1 • u i = 0 := by
      have hsum_coe : ∑ p : s, w p.1 • p.1.2 = 0 := by
        rw [← h2]
        exact Finset.sum_coe_sort s (fun p => w p • p.2)
      rw [← hsum_coe, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsnd := congrArg Prod.snd (hu₀_eq (e i))
      dsimp only [φ, u] at hsnd ⊢
      rw [hsnd]
    calc
      ∑ i : Fin (Fintype.card s), c i • u i =
          ∑ i : Fin (Fintype.card s), (d : ℝ) • (w (e i).1 • u i) := by
          refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; rw [smul_smul]
      _ = (d : ℝ) • ∑ i : Fin (Fintype.card s), w (e i).1 • u i := (Finset.smul_sum).symm
      _ = 0 := by rw [h2_fin, smul_zero]
  · intro i; exact (hu₀_C (e i)).2

/-- Helper: for any John decomposition `∑ c_i (u_i ⊗ u_i) = id`, the trace of any linear
endomorphism `P` is `∑ c_i ⟪P (u_i), u_i⟫`. -/
private lemma trace_eq_sum_inner_of_john_decomposition [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hJD : IsJohnDecomposition u c) (P : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E P = ∑ i, c i * ⟪P (u i), u i⟫ := by
  have hP : P = ∑ i, c i • rankOne (P (u i)) (u i) := by
    calc
      P = P.comp LinearMap.id := (LinearMap.comp_id P).symm
      _ = P.comp (∑ i, c i • rankOne (u i) (u i)) := by rw [hJD.sum_rankOne]
      _ = ∑ i, c i • rankOne (P (u i)) (u i) := by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            rankOne_apply, map_sum, map_smul]
  conv_lhs => rw [hP]
  simp only [map_sum, map_smul, trace_rankOne, smul_eq_mul]

/-- Spectral AM-GM with equality characterization: if `P` is symmetric positive-semidefinite with
`trace P ≤ d = finrank ℝ E`, then `det P ≤ 1`, with equality `det P = 1` implying `P = id`. -/
private lemma det_le_one_and_eq_id_of_trace_le [FiniteDimensional ℝ E]
    {P : E →ₗ[ℝ] E} (hP_symm : P.IsSymmetric) (hP_psd : ∀ x : E, 0 ≤ ⟪P x, x⟫)
    (htr : LinearMap.trace ℝ E P ≤ (Module.finrank ℝ E : ℝ)) :
    LinearMap.det P ≤ 1 ∧ (LinearMap.det P = 1 → P = LinearMap.id) := by
  set d := Module.finrank ℝ E
  let b := hP_symm.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hP_symm.eigenvalues rfl
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j => by
    have h := hP_psd (b j)
    rw [hP_symm.apply_eigenvectorBasis rfl j, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one] at h
    exact h
  have hdet : LinearMap.det P = ∏ j : Fin d, lam j := isSymmetric_det_eq_prod_eigenvalues hP_symm
  have hsum : ∑ j : Fin d, lam j ≤ d := by
    rwa [← isSymmetric_trace_eq_sum_eigenvalues hP_symm]
  have hle : LinearMap.det P ≤ 1 := by
    rw [hdet]
    by_cases hzero : ∃ j : Fin d, lam j = 0
    · obtain ⟨j, hj⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
      exact zero_le_one
    · push Not at hzero
      have hpos : ∀ j : Fin d, 0 < lam j := fun j => lt_of_le_of_ne (hlam_nn j) (Ne.symm (hzero j))
      have hlog : Real.log (∏ j : Fin d, lam j) ≤ 0 := by
        rw [Real.log_prod fun j _ => (hpos j).ne']
        calc
          ∑ j : Fin d, Real.log (lam j) ≤ ∑ j : Fin d, (lam j - 1) :=
            Finset.sum_le_sum fun j _ => Real.log_le_sub_one_of_pos (hpos j)
          _ = (∑ j : Fin d, lam j) - (d : ℝ) := by
              simp [Finset.sum_sub_distrib]
          _ ≤ 0 := by linarith
      have hprod_pos : 0 < ∏ j : Fin d, lam j := Finset.prod_pos fun j _ => hpos j
      rw [← Real.exp_log hprod_pos]
      exact (Real.exp_le_exp.mpr hlog).trans_eq Real.exp_zero
  refine ⟨hle, fun hdet1 => ?_⟩
  rw [hdet] at hdet1
  have hpos : ∀ j : Fin d, 0 < lam j := fun j => by
    refine lt_of_le_of_ne (hlam_nn j) fun h0 => ?_
    have hprod0 : ∏ k : Fin d, lam k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
    linarith
  have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ lam j - 1 - Real.log (lam j) :=
    fun j _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hpos j))
  have hlog_sum : ∑ j : Fin d, Real.log (lam j) = 0 := by
    rw [← Real.log_prod fun j _ => (hpos j).ne', hdet1, Real.log_one]
  have hsum_diff : ∑ j : Fin d, (lam j - 1 - Real.log (lam j)) ≤ 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hlog_sum, sub_zero]
    linarith
  have hsum_zero : ∑ j : Fin d, (lam j - 1 - Real.log (lam j)) = 0 :=
    le_antisymm hsum_diff (Finset.sum_nonneg hdiff_nn)
  have hlam_eq_one : ∀ j : Fin d, lam j = 1 := fun j => by
    have hj0 : lam j - 1 - Real.log (lam j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_zero j (Finset.mem_univ j)
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (hpos j) hne
    linarith
  apply b.toBasis.ext
  intro j
  change P (b j) = b j
  rw [hP_symm.apply_eigenvectorBasis rfl j, RCLike.ofReal_real_eq_id, id_eq]
  change lam j • b j = b j
  rw [hlam_eq_one j, one_smul]

/-- **Converse of Fritz John's Theorem (Ball, Theorem 3.1):**
if `closedBall 0 1 ⊆ K` and there exists a balanced John decomposition at contact points
(`IsJohnDecomposition u c`, `∑ c_i • u_i = 0`, `supportFn K (u_i) = 1`), then `K` is in John's
position (i.e. `closedBall 0 1` is a maximal-volume inscribed ellipsoid of `K`). -/
theorem isJohnPosition_of_john_decomposition [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hB : closedBall (0 : E) 1 ⊆ (K : Set E))
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hJD : IsJohnDecomposition u c)
    (hcenter : ∑ i, c i • u i = 0)
    (hsup : ∀ i, supportFn K (u i) = 1) :
    IsJohnPosition (K : Set E) := by
  refine ⟨hB, fun T b hsub => ?_⟩
  obtain ⟨P, hP_symm, hP_psd, hP_img, hP_det⟩ := exists_posSemidef_ellipsoid_eq T
  have hinner_le : ∀ i, ⟪P (u i), u i⟫ + ⟪b, u i⟫ ≤ 1 := fun i => by
    have huB : u i ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hJD.norm_eq_one i]
    have hPu : P (u i) ∈ T '' closedBall (0 : E) 1 := hP_img ▸ ⟨u i, huB, rfl⟩
    rcases hPu with ⟨x, hxB, hxP⟩
    have hmem : P (u i) + b ∈ (K : Set E) := by
      rw [← hxP]; exact hsub ⟨x, hxB, rfl⟩
    have hle := inner_le_supportFn hmem (u i)
    rw [hsup i, inner_add_left] at hle
    exact hle
  have htr : LinearMap.trace ℝ E P ≤ (Module.finrank ℝ E : ℝ) := by
    have hb_sum : ∑ i, c i * ⟪b, u i⟫ = 0 := by
      have : ∑ i, c i * ⟪b, u i⟫ = ⟪b, ∑ i, c i • u i⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]
      rw [this, hcenter, inner_zero_right]
    have hsum_le : ∑ i, c i * (⟪P (u i), u i⟫ + ⟪b, u i⟫) ≤ ∑ i, c i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hinner_le i) (hJD.weight_pos i).le
    have hsplit : ∑ i, c i * (⟪P (u i), u i⟫ + ⟪b, u i⟫) =
        (∑ i, c i * ⟪P (u i), u i⟫) + ∑ i, c i * ⟪b, u i⟫ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    rw [hsplit, hb_sum, add_zero, ← trace_eq_sum_inner_of_john_decomposition hJD P,
      hJD.sum_weights] at hsum_le
    exact hsum_le
  rw [← hP_det]
  exact (det_le_one_and_eq_id_of_trace_le hP_symm hP_psd htr).1

/-- **Complete Fritz John Characterization (Ball, Theorem 3.1):**
when `closedBall 0 1 ⊆ K`, `K` is in John's position if and only if there exist contact points
`u : Fin m → E` and positive weights `c : Fin m → ℝ` forming a balanced John decomposition. -/
theorem isJohnPosition_iff_john_decomposition [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hB : closedBall (0 : E) 1 ⊆ (K : Set E)) :
    IsJohnPosition (K : Set E) ↔
      ∃ (m : ℕ) (u : Fin m → E) (c : Fin m → ℝ),
        IsJohnDecomposition u c ∧
        (∑ i, c i • u i = 0) ∧
        (∀ i, supportFn K (u i) = 1) :=
  ⟨fun hJ => john_decomposition_of_john_position K hJ,
    fun ⟨_, _, _, hJD, hcenter, hsup⟩ =>
      isJohnPosition_of_john_decomposition K hB hJD hcenter hsup⟩

/-- **Uniqueness of the John Ellipsoid in John's Position:**
if `K` is in John's position and an inscribed affine ellipsoid `b + T(B₁) ⊆ K` attains the
maximal volume `|det T| = 1`, then `b = 0` and `T(B₁) = B₁`. -/
theorem eq_closedBall_of_isJohnPosition_of_det_eq_one [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E))
    (T : E →ₗ[ℝ] E) (b : E)
    (hsub : (fun x => T x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E))
    (hdet : |LinearMap.det T| = 1) :
    b = 0 ∧ T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
  obtain ⟨m, u, c, hJD, hcenter, hsup⟩ := john_decomposition_of_john_position K hJ
  obtain ⟨P, hP_symm, hP_psd, hP_img, hP_det⟩ := exists_posSemidef_ellipsoid_eq T
  have hinner_le : ∀ i, ⟪P (u i), u i⟫ + ⟪b, u i⟫ ≤ 1 := fun i => by
    have huB : u i ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hJD.norm_eq_one i]
    have hPu : P (u i) ∈ T '' closedBall (0 : E) 1 := hP_img ▸ ⟨u i, huB, rfl⟩
    rcases hPu with ⟨x, hxB, hxP⟩
    have hmem : P (u i) + b ∈ (K : Set E) := by
      rw [← hxP]; exact hsub ⟨x, hxB, rfl⟩
    have hle := inner_le_supportFn hmem (u i)
    rw [hsup i, inner_add_left] at hle
    exact hle
  have hb_sum : ∑ i, c i * ⟪b, u i⟫ = 0 := by
    have : ∑ i, c i * ⟪b, u i⟫ = ⟪b, ∑ i, c i • u i⟫ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]
    rw [this, hcenter, inner_zero_right]
  have htr : LinearMap.trace ℝ E P ≤ (Module.finrank ℝ E : ℝ) := by
    have hsum_le : ∑ i, c i * (⟪P (u i), u i⟫ + ⟪b, u i⟫) ≤ ∑ i, c i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [mul_one] using mul_le_mul_of_nonneg_left (hinner_le i) (hJD.weight_pos i).le
    have hsplit : ∑ i, c i * (⟪P (u i), u i⟫ + ⟪b, u i⟫) =
        (∑ i, c i * ⟪P (u i), u i⟫) + ∑ i, c i * ⟪b, u i⟫ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    rw [hsplit, hb_sum, add_zero, ← trace_eq_sum_inner_of_john_decomposition hJD P,
      hJD.sum_weights] at hsum_le
    exact hsum_le
  have hP_id : P = LinearMap.id :=
    (det_le_one_and_eq_id_of_trace_le hP_symm hP_psd htr).2 (hP_det.trans hdet)
  have hT_img : T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
    rw [← hP_img, hP_id]
    simp
  have hb_le : ∀ i, ⟪b, u i⟫ ≤ 0 := fun i => by
    have h := hinner_le i
    rw [hP_id, LinearMap.id_apply, real_inner_self_eq_norm_sq, hJD.norm_eq_one i, one_pow] at h
    linarith
  have hb_zero_i : ∀ i, ⟪b, u i⟫ = 0 := fun i => by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ c j * (-⟪b, u j⟫) := fun j _ =>
      mul_nonneg (hJD.weight_pos j).le (neg_nonneg.mpr (hb_le j))
    have hsum0 : ∑ j : Fin m, c j * (-⟪b, u j⟫) = 0 := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, hb_sum, neg_zero]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hc0 | hbu0
    · exact absurd hc0 (hJD.weight_pos i).ne'
    · exact neg_eq_zero.mp hbu0
  have hb_eq : b = 0 := by
    have hnsq := hJD.norm_sq_eq_sum b
    simp_rw [hb_zero_i, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero] at hnsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  exact ⟨hb_eq, hT_img⟩

/-- **Uniqueness of the Maximal-Volume Inscribed Ellipsoid (John Ellipsoid):**
any two maximal-volume inscribed affine ellipsoids of a convex body `K` with nonempty interior
coincide as sets and have the same center. -/
theorem unique_max_det_inscribed_ellipsoid [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    {T₁ T₂ : E →ₗ[ℝ] E} {c₁ c₂ : E}
    (hsub₁ : (fun x => T₁ x + c₁) '' closedBall (0 : E) 1 ⊆ (K : Set E))
    (hsub₂ : (fun x => T₂ x + c₂) '' closedBall (0 : E) 1 ⊆ (K : Set E))
    (hmax₁ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₁|)
    (hmax₂ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₂|) :
    (fun x => T₁ x + c₁) '' closedBall (0 : E) 1 =
      (fun x => T₂ x + c₂) '' closedBall (0 : E) 1 ∧ c₁ = c₂ := by
  obtain ⟨T₀, c₀, hsub₀, _⟩ := exists_max_det_inscribed_ellipsoid K hint
  have hdet1_pos : 0 < |LinearMap.det T₁| :=
    lt_of_lt_of_le (abs_pos.mpr T₀.isUnit_det'.ne_zero) (hmax₁ T₀ c₀ hsub₀)
  have hdet1_ne : LinearMap.det T₁ ≠ 0 := abs_pos.mp hdet1_pos
  have hdet_eq : |LinearMap.det T₁| = |LinearMap.det T₂| :=
    le_antisymm (hmax₂ T₁ c₁ hsub₁) (hmax₁ T₂ c₂ hsub₂)
  let e₁ : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero T₁ hdet1_ne
  have he₁_coe : (e₁ : E →ₗ[ℝ] E) = T₁ := rfl
  let KA : ConvexBody E :=
    mapLinear e₁.symm.toContinuousLinearMap (K + bodySingleton (-c₁))
  have hKA_coe : (KA : Set E) = (fun x => e₁.symm (x - c₁)) '' (K : Set E) := by
    ext y
    simp only [KA, coe_mapLinear, ConvexBody.coe_add, coe_bodySingleton, Set.mem_image,
      Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + -c₁, ⟨x, hx, -c₁, rfl, rfl⟩, by simp [sub_eq_add_neg]⟩
  have hKA_J : IsJohnPosition (KA : Set E) := by
    refine ⟨?_, ?_⟩
    · rw [hKA_coe]
      intro x hx
      refine ⟨T₁ x + c₁, hsub₁ ⟨x, hx, rfl⟩, ?_⟩
      change e₁.symm (e₁ x + c₁ - c₁) = x
      rw [add_sub_cancel_right, e₁.symm_apply_apply]
    · intro S b hSsub
      have hSsubK : (fun x => (T₁.comp S) x + (T₁ b + c₁)) '' closedBall (0 : E) 1 ⊆
          (K : Set E) := by
        rintro _ ⟨x, hx, rfl⟩
        have hmem : S x + b ∈ (KA : Set E) := hSsub ⟨x, hx, rfl⟩
        rw [hKA_coe] at hmem
        rcases hmem with ⟨y, hyK, hy⟩
        have hy' : T₁ (S x + b) = y - c₁ := by
          change e₁ (S x + b) = y - c₁
          rw [← hy, e₁.apply_symm_apply]
        have hy_eq : (T₁.comp S) x + (T₁ b + c₁) = y := by
          simp only [LinearMap.comp_apply]
          have := map_add T₁ (S x) b
          rw [← add_assoc, ← this, hy', sub_add_cancel]
        dsimp only
        rwa [hy_eq]
      have hle := hmax₁ (T₁.comp S) (T₁ b + c₁) hSsubK
      rw [LinearMap.det_comp, abs_mul] at hle
      exact (mul_le_iff_le_one_right hdet1_pos).mp hle
  let T' : E →ₗ[ℝ] E := (e₁.symm : E →ₗ[ℝ] E).comp T₂
  let b' : E := e₁.symm (c₂ - c₁)
  have hsub' : (fun x => T' x + b') '' closedBall (0 : E) 1 ⊆ (KA : Set E) := by
    rw [hKA_coe]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T₂ x + c₂, hsub₂ ⟨x, hx, rfl⟩, ?_⟩
    dsimp only [T', b']
    change e₁.symm (T₂ x + c₂ - c₁) = e₁.symm (T₂ x) + e₁.symm (c₂ - c₁)
    rw [← map_add]
    congr 1
    abel
  have hdet' : |LinearMap.det T'| = 1 := by
    dsimp only [T']
    rw [LinearMap.det_comp, abs_mul, LinearEquiv.det_coe_symm, he₁_coe, abs_inv, ← hdet_eq,
      inv_mul_cancel₀ hdet1_pos.ne']
  obtain ⟨hb'_eq, hT'_img⟩ :=
    eq_closedBall_of_isJohnPosition_of_det_eq_one KA hKA_J T' b' hsub' hdet'
  have hc_eq : c₁ = c₂ := by
    have : c₂ - c₁ = 0 := by
      have h := congrArg e₁ hb'_eq
      simpa [b'] using h
    exact (sub_eq_zero.mp this).symm
  have hT_img : T₁ '' closedBall (0 : E) 1 = T₂ '' closedBall (0 : E) 1 := by
    have h1 := congrArg (fun S : Set E => e₁ '' S) hT'_img
    have hlhs : e₁ '' (T' '' closedBall (0 : E) 1) = T₂ '' closedBall (0 : E) 1 := by
      ext y
      simp only [Set.mem_image, T', LinearMap.comp_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (e₁.apply_symm_apply (T₂ x)).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e₁.symm (T₂ x), ⟨x, hx, rfl⟩, e₁.apply_symm_apply (T₂ x)⟩
    rw [hlhs] at h1
    exact h1.symm
  refine ⟨?_, hc_eq⟩
  subst hc_eq
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : T₁ x ∈ T₂ '' closedBall (0 : E) 1 := hT_img ▸ ⟨x, hx, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    exact ⟨z, hz, by rw [hz_eq]⟩
  · rintro ⟨x, hx, rfl⟩
    have hmem : T₂ x ∈ T₁ '' closedBall (0 : E) 1 := hT_img.symm ▸ ⟨x, hx, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    exact ⟨z, hz, by rw [hz_eq]⟩

/-- **General containment in John's position (Ball, Lecture 3):**
if `K : ConvexBody E` is in John's position in dimension `d = finrank ℝ E ≥ 1`, then
`K ⊆ d • closedBall 0 1` (i.e. `∀ x ∈ K, ‖x‖ ≤ d`). -/
theorem subset_finrank_smul_of_john_position [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E)) :
    (K : Set E) ⊆ (Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1 := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨m, u, c, hJD, hcenter, hsup⟩ := john_decomposition_of_john_position K hJ
  have hcb_eq : (d : ℝ) • closedBall (0 : E) 1 = closedBall (0 : E) (d : ℝ) := by
    ext y
    simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
      exact (mul_le_mul_of_nonneg_left hz hd_pos.le).trans_eq (mul_one _)
    · intro hy
      refine ⟨(d : ℝ)⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
        inv_mul_le_iff₀ hd_pos, mul_one]
      exact hy
  rw [hcb_eq]
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]; exact hd_pos.le
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let v : E := -(‖y‖⁻¹ • y)
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn),
        inv_mul_cancel₀ hyn.ne']
    have hyv : ⟪y, v⟫ = -‖y‖ := by
      dsimp only [v]
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hyn.ne']
    have hterm : ∀ i, c i * (1 - ⟪y, u i⟫) * ⟪v, u i⟫ ≤ c i * (1 - ⟪y, u i⟫) := fun i => by
      have h1 : 0 ≤ 1 - ⟪y, u i⟫ := by
        have := inner_le_supportFn hy (u i)
        rw [hsup i] at this
        linarith
      have h2 : ⟪v, u i⟫ ≤ 1 := by
        calc
          ⟪v, u i⟫ ≤ ‖v‖ * ‖u i‖ := real_inner_le_norm v (u i)
          _ = 1 := by rw [hv_norm, hJD.norm_eq_one i, mul_one]
      have hnn : 0 ≤ c i * (1 - ⟪y, u i⟫) := mul_nonneg (hJD.weight_pos i).le h1
      simpa [mul_one] using mul_le_mul_of_nonneg_left h2 hnn
    have hsum_le : ∑ i, c i * (1 - ⟪y, u i⟫) * ⟪v, u i⟫ ≤ ∑ i, c i * (1 - ⟪y, u i⟫) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hlhs : ∑ i, c i * (1 - ⟪y, u i⟫) * ⟪v, u i⟫ = ‖y‖ := by
      have hsplit : ∑ i, c i * (1 - ⟪y, u i⟫) * ⟪v, u i⟫ =
          (∑ i, c i * ⟪v, u i⟫) - ∑ i, c i * ⟪y, u i⟫ * ⟪v, u i⟫ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h1 : ∑ i, c i * ⟪v, u i⟫ = 0 := by
        have := congrArg (fun z : E => ⟪v, z⟫) hcenter
        rw [inner_sum, inner_zero_right] at this
        simpa [inner_smul_right] using this
      rw [hsplit, h1, zero_sub, ← hJD.inner_eq_sum y v, hyv, neg_neg]
    have hrhs : ∑ i, c i * (1 - ⟪y, u i⟫) = (d : ℝ) := by
      have hsplit : ∑ i, c i * (1 - ⟪y, u i⟫) = (∑ i, c i) - ∑ i, c i * ⟪y, u i⟫ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h1 : ∑ i, c i * ⟪y, u i⟫ = 0 := by
        have := congrArg (fun z : E => ⟪y, z⟫) hcenter
        rw [inner_sum, inner_zero_right] at this
        simpa [inner_smul_right] using this
      rw [hsplit, h1, sub_zero, hJD.sum_weights]
    linarith

/-- **Origin-symmetric containment in John's position (Ball, Lecture 3):**
if `K : ConvexBody E` is origin-symmetric and in John's position in dimension `d ≥ 1`, then
`K ⊆ √d • closedBall 0 1` (i.e. `∀ x ∈ K, ‖x‖ ≤ √d`). -/
theorem subset_sqrt_finrank_smul_of_john_position [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (hJ : IsJohnPosition (K : Set E)) :
    (K : Set E) ⊆ Real.sqrt (Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1 := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  obtain ⟨m, u, c, hJD, _, hsup⟩ := john_decomposition_of_john_position K hJ
  have hcb_eq : Real.sqrt (d : ℝ) • closedBall (0 : E) 1 =
    closedBall (0 : E) (Real.sqrt (d : ℝ)) := by
    ext y
    simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsd_pos]
      exact (mul_le_mul_of_nonneg_left hz hsd_pos.le).trans_eq (mul_one _)
    · intro hy
      refine ⟨(Real.sqrt (d : ℝ))⁻¹ • y, ?_,
        by rw [smul_smul, mul_inv_cancel₀ hsd_pos.ne', one_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsd_pos),
        inv_mul_le_iff₀ hsd_pos, mul_one]
      exact hy
  rw [hcb_eq]
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
    rw [hJD.norm_sq_eq_sum x]
    calc
      ∑ i, c i * ⟪x, u i⟫ ^ 2 ≤ ∑ i, c i * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpos : ⟪x, u i⟫ ≤ 1 := by rw [← hsup i]; exact inner_le_supportFn hx (u i)
        have hneg : -⟪x, u i⟫ ≤ 1 := by
          have := inner_le_supportFn (hsym x hx) (u i)
          rw [inner_neg_left, hsup i] at this
          exact this
        have habs : |⟪x, u i⟫| ≤ 1 := abs_le.mpr ⟨by linarith, hpos⟩
        have hsq1 : ⟪x, u i⟫ ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ⟪x, u i⟫]
        exact mul_le_mul_of_nonneg_left hsq1 (hJD.weight_pos i).le
      _ = (d : ℝ) := by simp [hJD.sum_weights, d]
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsq

/-- **Dvoretzky–Rogers Lemma (Ball, Lecture 4):**
if `K : ConvexBody E` is in John's position (`IsJohnPosition K`) in dimension `d ≥ 1`, then for any
`m ≤ d` there exist orthonormal vectors `e : Fin m → E` such that
`√((d - j) / d) ≤ gauge K (e j)`. -/
theorem dvoretzky_rogers_lemma [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hJ : IsJohnPosition (K : Set E)) (m : ℕ) (hm : m ≤ Module.finrank ℝ E) :
    ∃ e : Fin m → E, Orthonormal ℝ e ∧
      ∀ j : Fin m, Real.sqrt (((Module.finrank ℝ E - j.1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
        gauge (K : Set E) (e j) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have h0K : (0 : E) ∈ interior (K : Set E) :=
    mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall.trans hJ.1, isOpen_ball,
      mem_ball_self zero_lt_one⟩
  obtain ⟨k, u, c, hJD, _, hsup⟩ := john_decomposition_of_john_position K hJ
  have hu_polar : ∀ i, u i ∈ polarBody (K : Set E) := fun i x hx => by
    rw [← hsup i]; exact inner_le_supportFn hx (u i)
  have hgauge_ge : ∀ (x : E) (i : Fin k), ⟪x, u i⟫ ≤ gauge (K : Set E) x := fun x i => by
    rw [← supportFn_bodyPolar_eq_gauge K h0K]
    have hmem : u i ∈ bodyPolar (K : Set E) h0K := by
      rw [← SetLike.mem_coe, coe_bodyPolar]; exact hu_polar i
    rw [real_inner_comm]
    exact inner_le_supportFn hmem x
  -- Construct `e : Fin n → E` by induction on `n ≤ d`.
  suffices ∀ n : ℕ, n ≤ d →
      ∃ e : Fin n → E, Orthonormal ℝ e ∧
        ∀ j : Fin n, Real.sqrt (((d - j.1 : ℕ) : ℝ) / (d : ℝ)) ≤ gauge (K : Set E) (e j) from
    this m hm
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun j => j.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, horth, hge⟩ := ih (Nat.le_of_succ_le hn)
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range e)
    let H : Submodule ℝ E := Sᗮ
    have hS_fin : Module.finrank ℝ S = n := by
      have hli : LinearIndependent ℝ e := horth.linearIndependent
      simpa [S, Fintype.card_fin] using finrank_span_eq_card hli
    have hH_fin : Module.finrank ℝ H = d - n := by
      have hadd : Module.finrank ℝ S + Module.finrank ℝ H = d :=
        Submodule.finrank_add_finrank_orthogonal S
      omega
    obtain ⟨i, hi⟩ := hJD.exists_sq_norm_proj_ge H
    rw [hH_fin] at hi
    set p : E := (H.orthogonalProjectionOnto (u i) : E)
    have hpos_ratio : (0 : ℝ) < ((d - n : ℕ) : ℝ) / (d : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hd_pos
    have hp_pos : 0 < ‖p‖ := by
      have hsq : 0 < ‖p‖ ^ 2 := lt_of_lt_of_le hpos_ratio hi
      nlinarith [norm_nonneg p]
    let v : E := ‖p‖⁻¹ • p
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
    have hv_mem_H : v ∈ H := H.smul_mem _ (H.orthogonalProjectionOnto (u i)).2
    have hv_orth : ∀ j : Fin n, ⟪e j, v⟫ = 0 := fun j => by
      have heS : e j ∈ S := Submodule.subset_span ⟨j, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal heS hv_mem_H
    have hv_gauge : Real.sqrt (((d - n : ℕ) : ℝ) / (d : ℝ)) ≤ gauge (K : Set E) v := by
      have hinner : ⟪v, u i⟫ = ‖p‖ := by
        have hproj : ⟪p, u i⟫ = ‖p‖ ^ 2 := by
          have h := H.inner_orthogonalProjectionOnto_eq_of_mem_left
            (H.orthogonalProjectionOnto (u i)) (u i)
          have h1 : ⟪p, p⟫ = ⟪p, u i⟫ := h
          rw [← h1, real_inner_self_eq_norm_sq]
        dsimp only [v]
        rw [inner_smul_left, RCLike.conj_to_real, hproj]
        field_simp [hp_pos.ne']
      calc
        Real.sqrt (((d - n : ℕ) : ℝ) / (d : ℝ)) ≤ Real.sqrt (‖p‖ ^ 2) := Real.sqrt_le_sqrt hi
        _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)
        _ = ⟪v, u i⟫ := hinner.symm
        _ ≤ gauge (K : Set E) v := hgauge_ge v i
    let e' : Fin (n + 1) → E := Fin.snoc e v
    refine ⟨e', ⟨?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [e'] using hv_norm
      · simpa [e'] using horth.1 k
    · intro j₁ j₂
      refine Fin.lastCases ?_ (fun k₁ => ?_) j₁
      · refine Fin.lastCases (fun h => absurd rfl h) (fun k₂ _ => ?_) j₂
        simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
        rw [real_inner_comm]
        exact hv_orth k₂
      · refine Fin.lastCases (fun _ => ?_) (fun k₂ hk => ?_) j₂
        · simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
          exact hv_orth k₁
        · simp only [e', Fin.snoc_castSucc]
          exact horth.2 fun h => hk (congrArg Fin.castSucc h)
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [e'] using hv_gauge
      · simpa [e'] using hge k

/-- **Fritz John's Theorem (General Convex Bodies, Ball Lecture 3):**
for every `K : ConvexBody E` with nonempty interior in dimension `d ≥ 1`, there exists an affine
equivalence `A : E ≃ᵃ[ℝ] E` such that `A '' K` is in John's position and
`closedBall 0 1 ⊆ A '' K ⊆ d • closedBall 0 1`. -/
theorem john_theorem [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      IsJohnPosition (A '' (K : Set E)) ∧
      closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ (Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1 := by
  obtain ⟨A, hJ⟩ := exists_affineEquiv_isJohnPosition K hint
  let KA : ConvexBody E :=
    mapLinear A.linear.toContinuousLinearMap K + bodySingleton (A 0)
  have hKA_coe : (KA : Set E) = A '' (K : Set E) := by
    ext y
    simp only [KA, ConvexBody.coe_add, coe_mapLinear, coe_bodySingleton, Set.mem_add,
      Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      refine ⟨x, hx, ?_⟩
      have h := A.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      change A x = A.linear x + A 0
      rw [h, add_comm]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨A.linear x, ⟨x, hx, rfl⟩, A 0, rfl, ?_⟩
      have h := A.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      change A.linear x + A 0 = A x
      rw [h, add_comm]
  have hKA_J : IsJohnPosition (KA : Set E) := hKA_coe.symm ▸ hJ
  have hsub := subset_finrank_smul_of_john_position KA hKA_J
  rw [hKA_coe] at hsub
  exact ⟨A, hJ, hJ.1, hsub⟩

/-- **Fritz John's Theorem (Origin-Symmetric Convex Bodies, Ball Lecture 3):**
for every origin-symmetric `K : ConvexBody E` with `0 ∈ interior K` in dimension `d ≥ 1`, there
exists `T : E ≃ₗ[ℝ] E` such that `T '' K` is in John's position and
`closedBall 0 1 ⊆ T '' K ⊆ √d • closedBall 0 1`. -/
theorem john_theorem_symmetric [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      IsJohnPosition (T '' (K : Set E)) ∧
      closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Real.sqrt (Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1 := by
  obtain ⟨T, hJ⟩ := exists_linearEquiv_isJohnPosition_of_isOriginSymmetric K hsym h0
  let KT : ConvexBody E := mapLinear T.toContinuousLinearMap K
  have hKT_coe : (KT : Set E) = T '' (K : Set E) := coe_mapLinear _ K
  have hKT_sym : IsOriginSymmetric (KT : Set E) := by
    rw [hKT_coe]; exact isOriginSymmetric_linearMap_image T.toLinearMap hsym
  have hKT_J : IsJohnPosition (KT : Set E) := hKT_coe.symm ▸ hJ
  have hsub := subset_sqrt_finrank_smul_of_john_position KT hKT_sym hKT_J
  rw [hKT_coe] at hsub
  exact ⟨T, hJ, hJ.1, hsub⟩

/-- A set `K ⊆ E` is in **Löwner's position** if `K ⊆ closedBall 0 1` and the unit closed ball
minimizes `|det T|` among all enclosing affine ellipsoids `K ⊆ c + T(closedBall 0 1)`. -/
@[expose]
def IsLoewnerPosition (K : Set E) : Prop :=
  K ⊆ closedBall (0 : E) 1 ∧
    ∀ (T : E →ₗ[ℝ] E) (c : E),
      K ⊆ (fun x => T x + c) '' closedBall (0 : E) 1 → 1 ≤ |LinearMap.det T|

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

/-- **Uniqueness of the Minimal-Volume Enclosing Ellipsoid (Löwner Ellipsoid):**
for an origin-symmetric convex body `K` with `0 ∈ interior K` whose polar is in John's position,
any enclosing affine ellipsoid `K ⊆ c + T(B₁)` attaining minimal volume `|det T| = 1` satisfies
`c = 0` and `T(B₁) = B₁`. -/
theorem eq_closedBall_of_isLoewnerPosition_of_det_eq_one [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E))
    (hJ : IsJohnPosition (polarBody (K : Set E)))
    (T : E →ₗ[ℝ] E) (c : E)
    (hsub : (K : Set E) ⊆ (fun x => T x + c) '' closedBall (0 : E) 1)
    (hdet : |LinearMap.det T| = 1) :
    c = 0 ∧ T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
  have hdet_ne : LinearMap.det T ≠ 0 := by
    intro h0det; rw [h0det, abs_zero] at hdet; norm_num at hdet
  let Teq : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero T hdet_ne
  have hTeq_coe : (Teq : E →ₗ[ℝ] E) = T := rfl
  have hsub0 : (K : Set E) ⊆ T '' closedBall (0 : E) 1 := by
    intro y hy
    rcases hsub hy with ⟨x₁, hx₁, hx₁_eq⟩
    rcases hsub (hsym y hy) with ⟨x₂, hx₂, hx₂_eq⟩
    refine ⟨(1 / 2 : ℝ) • (x₁ - x₂), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ‖x₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₁
      have h2 : ‖x₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hx₂
      linarith [norm_sub_le x₁ x₂]
    · rw [map_smul, map_sub]
      have hdiff : T x₁ - T x₂ = (2 : ℝ) • y := by
        dsimp only at hx₁_eq hx₂_eq
        have : T x₁ + c - (T x₂ + c) = y - (-y) := by rw [hx₁_eq, hx₂_eq]
        rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ y] at this
        exact this
      rw [hdiff, smul_smul]; norm_num
  let Kpol : ConvexBody E := bodyPolar (K : Set E) h0
  have hKpol_J : IsJohnPosition (Kpol : Set E) := by rwa [coe_bodyPolar]
  have hpol_sub : (fun x => (adjointLinearEquiv Teq.symm : E →ₗ[ℝ] E) x + 0) ''
      closedBall (0 : E) 1 ⊆ (Kpol : Set E) := by
    rw [coe_bodyPolar]
    have h1 : polarBody (ellipsoid Teq) ⊆ polarBody (K : Set E) :=
      polarBody_antitone hsub0
    rw [polarBody_ellipsoid, ellipsoid] at h1
    simpa [add_zero] using h1
  have hpol_det : |LinearMap.det (adjointLinearEquiv Teq.symm : E →ₗ[ℝ] E)| = 1 := by
    rw [adjointLinearEquiv_toLinearMap, det_adjoint_eq_det, LinearEquiv.det_coe_symm,
      hTeq_coe, abs_inv, hdet, inv_one]
  have hpol_eq := (eq_closedBall_of_isJohnPosition_of_det_eq_one Kpol hKpol_J
    (adjointLinearEquiv Teq.symm : E →ₗ[ℝ] E) 0 hpol_sub hpol_det).2
  have hT_img : T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
    have hconv_img : Convex ℝ (Teq '' closedBall (0 : E) 1) :=
      (convex_closedBall (0 : E) 1).linear_image Teq.toLinearMap
    have hcl_img : IsClosed (Teq '' closedBall (0 : E) 1) :=
      ((isCompact_closedBall (0 : E) 1).image Teq.toContinuousLinearEquiv.continuous).isClosed
    have h0_img : (0 : E) ∈ Teq '' closedBall (0 : E) 1 :=
      ⟨0, mem_closedBall_self zero_le_one, map_zero Teq⟩
    have hbip := polarBody_polarBody hconv_img hcl_img h0_img
    have hpol_Teq : polarBody (Teq '' closedBall (0 : E) 1) = closedBall (0 : E) 1 := by
      change polarBody (ellipsoid Teq) = closedBall (0 : E) 1
      rw [polarBody_ellipsoid, ellipsoid]
      exact hpol_eq
    change Teq '' closedBall (0 : E) 1 = closedBall (0 : E) 1
    rw [← hbip, hpol_Teq, polarBody_closedBall one_pos, inv_one]
  obtain ⟨m, u, w, hJD, _, hsup⟩ := john_decomposition_of_john_position Kpol hKpol_J
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have hsw := hJD.sum_weights
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsw
    have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
    linarith
  let u₀ : E := u ⟨0, hm_pos⟩
  have hu₀_norm : ‖u₀‖ = 1 := hJD.norm_eq_one ⟨0, hm_pos⟩
  have hu₀_mem : u₀ ∈ (K : Set E) := by
    rw [← polarBody_polarBody K.convex K.isClosed (interior_subset h0), mem_polarBody]
    intro y hy
    have hy' : y ∈ (Kpol : Set E) := by rwa [coe_bodyPolar]
    have hle := inner_le_supportFn hy' u₀
    rwa [hsup ⟨0, hm_pos⟩] at hle
  have hsub_shift : ∀ z ∈ (K : Set E), ‖z - c‖ ≤ 1 := fun z hz => by
    rcases hsub hz with ⟨x, hx, hxz⟩
    have hTx : T x ∈ closedBall (0 : E) 1 := hT_img ▸ ⟨x, hx, rfl⟩
    have hdiff : z - c = T x := by rw [← hxz, add_sub_cancel_right]
    rw [hdiff]
    exact mem_closedBall_zero_iff.mp hTx
  have hminus : ‖u₀ - c‖ ≤ 1 := hsub_shift u₀ hu₀_mem
  have hplus : ‖u₀ + c‖ ≤ 1 := by
    have h := hsub_shift (-u₀) (hsym u₀ hu₀_mem)
    have heq : -u₀ - c = -(u₀ + c) := by abel
    rwa [heq, norm_neg] at h
  have hpar : ‖u₀ + c‖ ^ 2 + ‖u₀ - c‖ ^ 2 = 2 * (‖u₀‖ ^ 2 + ‖c‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hc_sq : ‖c‖ ^ 2 ≤ 0 := by
    have h1 : ‖u₀ + c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u₀ + c)]
    have h2 : ‖u₀ - c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u₀ - c)]
    rw [hu₀_norm, one_pow] at hpar
    linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hc_sq (sq_nonneg _))), hT_img⟩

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

end FritzJohn

end

end ConvexGeom
