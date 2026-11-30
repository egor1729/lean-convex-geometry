/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnEllipsoid
public import ConvexGeom.BanachSpace.BanachMazur
public import ConvexGeom.Metric.Blaschke

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Banach–Mazur Distance Bounds, Attainment, and Compactness

This module derives the linear and affine Banach–Mazur distance bounds from Fritz John's theorem
and establishes attainment of the infimum and sequential compactness of the linear and affine
Banach–Mazur compacta via Blaschke's selection theorem.

## Main statements

* `ConvexGeom.banachMazurDist_closedBall_le_sqrt_finrank`,
  `ConvexGeom.banachMazurDist_le_finrank`: John's `√d` and `d` linear Banach–Mazur bounds.
* `ConvexGeom.affineBanachMazurDist_closedBall_le_finrank`,
  `ConvexGeom.affineBanachMazurDist_le_finrank_sq`: John's `d` and `d²` affine bounds.
* `ConvexGeom.banachMazurDist_attained`, `ConvexGeom.affineBanachMazurDist_attained`: attainment
  of linear and affine Banach–Mazur distances.
* `ConvexGeom.exists_subseq_banachMazurDist_tendsto_one`,
  `ConvexGeom.exists_subseq_affineBanachMazurDist_tendsto_one`: sequential compactness of the
  linear and affine Banach–Mazur compacta.

## References

* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 3–4.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapter 2.
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Pointwise ENNReal Topology

namespace ConvexGeom

public section

/-! ### 5. Banach–Mazur Bounds, Attainment, and Compactness -/

section BanachMazurCompactum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper: joint convergence of continuous linear operator application `A n (x n) → A x`. -/
private lemma tendsto_clm_apply {A : ℕ → (E →L[ℝ] E)} {A₀ : E →L[ℝ] E} {x : ℕ → E} {x₀ : E}
    (hA : Tendsto A atTop (𝓝 A₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => A n (x n)) atTop (𝓝 (A₀ x₀)) := by
  rw [Metric.tendsto_atTop] at hA hx ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hx 1 one_pos
  set M : ℝ := ‖x₀‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := hA (ε / (2 * M)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hx (ε / (2 * (‖A₀‖ + 1))) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hxn : ‖x n‖ ≤ M := by
    have h1 : ‖x n - x₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn0
    have h2 := norm_sub_norm_le (x n) x₀
    dsimp only [M]; linarith
  have hAn : ‖A n - A₀‖ < ε / (2 * M) := by simpa [dist_eq_norm] using hN₁ n hn1
  have hx2 : ‖x n - x₀‖ < ε / (2 * (‖A₀‖ + 1)) := by simpa [dist_eq_norm] using hN₂ n hn2
  rw [dist_eq_norm]
  have hsplit : A n (x n) - A₀ x₀ = (A n - A₀) (x n) + A₀ (x n - x₀) := by
    simp [map_sub]
  rw [hsplit]
  have hterm1 : ‖(A n - A₀) (x n)‖ < ε / 2 := by
    calc
      ‖(A n - A₀) (x n)‖ ≤ ‖A n - A₀‖ * ‖x n‖ := (A n - A₀).le_opNorm (x n)
      _ ≤ ‖A n - A₀‖ * M := mul_le_mul_of_nonneg_left hxn (norm_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hAn hM
      _ = ε / 2 := by field_simp [hM.ne']
  have hterm2 : ‖A₀ (x n - x₀)‖ < ε / 2 := by
    have hden : 0 < ‖A₀‖ + 1 := by positivity
    calc
      ‖A₀ (x n - x₀)‖ ≤ ‖A₀‖ * ‖x n - x₀‖ := A₀.le_opNorm _
      _ ≤ (‖A₀‖ + 1) * ‖x n - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖A₀‖ + 1) * (ε / (2 * (‖A₀‖ + 1))) := mul_lt_mul_of_pos_left hx2 hden
      _ = ε / 2 := by field_simp [hden.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **John's Banach–Mazur Bound (Origin-Symmetric Bodies, Ball Lecture 3):**
for every origin-symmetric `K : ConvexBody E` with `0 ∈ interior K` in dimension `d ≥ 1`:
`banachMazurDist K (closedBall 0 1) ≤ √d`. -/
theorem banachMazurDist_closedBall_le_sqrt_finrank [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    banachMazurDist (K : Set E) (closedBall (0 : E) 1) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) := by
  set d := Module.finrank ℝ E
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hsd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_ge1
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := lt_of_lt_of_le zero_lt_one hsd_ge1
  obtain ⟨T, _, hBsub, hsubB⟩ := john_theorem_symmetric K hsym h0
  let S : E ≃ₗ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt (d : ℝ)) hsd_pos.ne').trans T.symm
  have hmem : Real.sqrt (d : ℝ) ∈ banachMazurSet (K : Set E) (closedBall (0 : E) 1) := by
    refine ⟨hsd_ge1, S, ?_, ?_⟩
    · intro x hx
      have hTx : T x ∈ Real.sqrt (d : ℝ) • closedBall (0 : E) 1 := hsubB ⟨x, hx, rfl⟩
      rcases hTx with ⟨u, hu, huTx⟩
      refine ⟨u, hu, ?_⟩
      dsimp only [S]
      rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
        show Real.sqrt (d : ℝ) • u = T x from huTx, T.symm_apply_apply]
    · rintro _ ⟨u, hu, rfl⟩
      rcases hBsub hu with ⟨x, hx, hTx⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [S]
      rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, ← hTx, ← map_smul,
        T.symm_apply_apply]
  exact csInf_le (bddBelow_banachMazurSet _ _) hmem

/-- **John's Banach–Mazur Diameter Bound (Origin-Symmetric Bodies, Ball Lecture 4):**
for any two origin-symmetric `K, L : ConvexBody E` with `0` in their interiors in dimension `d ≥ 1`:
`banachMazurDist K L ≤ d`. -/
theorem banachMazurDist_le_finrank [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : ConvexBody E)
    (hKsym : IsOriginSymmetric (K : Set E)) (hK0 : (0 : E) ∈ interior (K : Set E))
    (hLsym : IsOriginSymmetric (L : Set E)) (hL0 : (0 : E) ∈ interior (L : Set E)) :
    banachMazurDist (K : Set E) (L : Set E) ≤ (Module.finrank ℝ E : ℝ) := by
  set d := Module.finrank ℝ E
  have hB0 : (0 : E) ∈ interior (closedBall (0 : E) 1) :=
    mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall, isOpen_ball,
      mem_ball_self zero_lt_one⟩
  have hKB := banachMazurSet_nonempty hK0 K.isBounded hB0 isBounded_closedBall
  have hBL := banachMazurSet_nonempty hB0 isBounded_closedBall hL0 L.isBounded
  have h1 := banachMazurDist_closedBall_le_sqrt_finrank K hKsym hK0
  have h2 := banachMazurDist_closedBall_le_sqrt_finrank L hLsym hL0
  rw [banachMazurDist_symm (L : Set E)] at h2
  calc
    banachMazurDist (K : Set E) (L : Set E)
      ≤ banachMazurDist (K : Set E) (closedBall (0 : E) 1) *
          banachMazurDist (closedBall (0 : E) 1) (L : Set E) :=
        banachMazurDist_mul_triangle hKB hBL
    _ ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
        mul_le_mul h1 h2 (le_trans zero_le_one (one_le_banachMazurDist hBL)) (Real.sqrt_nonneg _)
    _ = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)

/-- **John's Affine Banach–Mazur Bound (General Convex Bodies, Ball Lecture 3):**
for every `K : ConvexBody E` with nonempty interior in dimension `d ≥ 1`:
`affineBanachMazurDist K (closedBall 0 1) ≤ d`. -/
theorem affineBanachMazurDist_closedBall_le_finrank [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    affineBanachMazurDist (K : Set E) (closedBall (0 : E) 1) ≤ (Module.finrank ℝ E : ℝ) := by
  set d := Module.finrank ℝ E
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd_ge1
  obtain ⟨A, _, hBsub, hsubB⟩ := john_theorem K hint
  let x₀ : E := A.symm 0
  have hshift : (fun z => z - x₀) '' (K : Set E) = A.linear.symm '' (A '' (K : Set E)) := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨A z, ⟨z, hz, rfl⟩, ?_⟩
      have hsub : A z - A x₀ = A.linear (z - x₀) := by
        have h := A.map_vadd x₀ (z - x₀)
        simp only [vadd_eq_add, sub_add_cancel] at h
        rw [h, add_sub_cancel_right]
      have hAx₀ : A x₀ = 0 := A.apply_symm_apply 0
      rw [hAx₀, sub_zero] at hsub
      rw [hsub, LinearEquiv.symm_apply_apply]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      have hsub : A z - A x₀ = A.linear (z - x₀) := by
        have h := A.map_vadd x₀ (z - x₀)
        simp only [vadd_eq_add, sub_add_cancel] at h
        rw [h, add_sub_cancel_right]
      have hAx₀ : A x₀ = 0 := A.apply_symm_apply 0
      rw [hAx₀, sub_zero] at hsub
      rw [hsub, LinearEquiv.symm_apply_apply]
  let S : E ≃ₗ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E (d : ℝ) hd_pos.ne').trans A.linear.symm
  have hmem : (d : ℝ) ∈ affineBanachMazurSet (K : Set E) (closedBall (0 : E) 1) := by
    refine ⟨hd_ge1, S, x₀, 0, ?_, ?_⟩
    · rw [hshift]
      rintro _ ⟨w, hw, rfl⟩
      rcases hsubB hw with ⟨u, hu, huw⟩
      refine ⟨u, ⟨u, hu, sub_zero u⟩, ?_⟩
      dsimp only [S]
      rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, show (d : ℝ) • u = w from huw]
    · rw [hshift]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨A.linear.symm u, ⟨u, hBsub hu, rfl⟩, ?_⟩
      dsimp only [S]
      rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, sub_zero, map_smul]
  exact csInf_le (bddBelow_affineBanachMazurSet _ _) hmem

/-- **John's Affine Banach–Mazur Diameter Bound (General Convex Bodies):**
for any two `K, L : ConvexBody E` with nonempty interiors in dimension `d ≥ 1`:
`affineBanachMazurDist K L ≤ d ^ 2`. -/
theorem affineBanachMazurDist_le_finrank_sq [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : ConvexBody E)
    (hKint : (interior (K : Set E)).Nonempty) (hLint : (interior (L : Set E)).Nonempty) :
    affineBanachMazurDist (K : Set E) (L : Set E) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
  set d := Module.finrank ℝ E
  have hBint : (interior (closedBall (0 : E) 1)).Nonempty :=
    ⟨0, mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall, isOpen_ball,
      mem_ball_self zero_lt_one⟩⟩
  have hKB := affineBanachMazurSet_nonempty hKint K.isBounded hBint isBounded_closedBall
  have hBL := affineBanachMazurSet_nonempty hBint isBounded_closedBall hLint L.isBounded
  have h1 := affineBanachMazurDist_closedBall_le_finrank K hKint
  have h2 := affineBanachMazurDist_closedBall_le_finrank L hLint
  rw [affineBanachMazurDist_symm (L : Set E)] at h2
  calc
    affineBanachMazurDist (K : Set E) (L : Set E)
      ≤ affineBanachMazurDist (K : Set E) (closedBall (0 : E) 1) *
          affineBanachMazurDist (closedBall (0 : E) 1) (L : Set E) :=
        affineBanachMazurDist_mul_triangle hKB hBL
    _ ≤ (d : ℝ) * (d : ℝ) :=
        mul_le_mul h1 h2 (le_trans zero_le_one (one_le_affineBanachMazurDist hBL))
          (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 := (sq _).symm

/-- John's bound improves to `d * √d` when one body is origin-symmetric. -/
theorem affineBanachMazurDist_le_finrank_mul_sqrt_of_isOriginSymmetric
    [FiniteDimensional ℝ E] [Nontrivial E] (K L : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty)
    (hLsym : IsOriginSymmetric (L : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) :
    affineBanachMazurDist (K : Set E) (L : Set E) ≤
      (Module.finrank ℝ E : ℝ) * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  let B := closedBall (0 : E) 1
  have hB : (0 : E) ∈ interior B :=
    mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩
  have hKB := affineBanachMazurSet_nonempty hK K.isBounded ⟨0, hB⟩ isBounded_closedBall
  have hBL := affineBanachMazurSet_nonempty ⟨0, hB⟩ isBounded_closedBall ⟨0, hL⟩ L.isBounded
  have h₁ := affineBanachMazurDist_closedBall_le_finrank K hK
  have h₂ : affineBanachMazurDist B (L : Set E) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := by
    rw [affineBanachMazurDist_symm B]
    exact (affineBanachMazurDist_le_banachMazurDist
      (banachMazurSet_nonempty hL L.isBounded hB isBounded_closedBall)).trans
      (banachMazurDist_closedBall_le_sqrt_finrank L hLsym hL)
  exact (affineBanachMazurDist_mul_triangle hKB hBL).trans
    (mul_le_mul h₁ h₂ (zero_le_one.trans (one_le_affineBanachMazurDist hBL)) (Nat.cast_nonneg _))

/-- **Attainment of Linear Banach–Mazur Distance:**
if `K, L : ConvexBody E` contain `0` in their interiors, then `banachMazurDist K L` is attained
by an actual linear equivalence `T : E ≃ₗ[ℝ] E`. -/
theorem banachMazurDist_attained [FiniteDimensional ℝ E]
    (K L : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) (hL0 : (0 : E) ∈ interior (L : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      (K : Set E) ⊆ T '' (L : Set E) ∧
      T '' (L : Set E) ⊆ banachMazurDist (K : Set E) (L : Set E) • (K : Set E) := by
  have hne := banachMazurSet_nonempty hK0 K.isBounded hL0 L.isBounded
  set d₀ := banachMazurDist (K : Set E) (L : Set E)
  have hd₀_ge1 : 1 ≤ d₀ := one_le_banachMazurDist hne
  have hex_seq : ∀ n : ℕ, ∃ r ∈ banachMazurSet (K : Set E) (L : Set E),
      r < d₀ + 1 / ((n : ℝ) + 1) := fun n =>
    Real.lt_sInf_add_pos hne (by positivity)
  choose r hr_mem hr_lt using hex_seq
  have hex_T : ∀ n : ℕ, ∃ T : E ≃ₗ[ℝ] E,
      (K : Set E) ⊆ T '' (L : Set E) ∧ T '' (L : Set E) ⊆ r n • (K : Set E) :=
    fun n => (hr_mem n).2
  choose T hKT hTL using hex_T
  obtain ⟨rK, hrK, hballK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
  obtain ⟨rL, hrL, hballL⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL0)
  obtain ⟨RK, hRK⟩ := K.isBounded.subset_closedBall (0 : E)
  obtain ⟨RL, hRL⟩ := L.isBounded.subset_closedBall (0 : E)
  have hRK_nn : 0 ≤ RK :=
    (norm_nonneg (0 : E)).trans (mem_closedBall_zero_iff.mp (hRK (interior_subset hK0)))
  have hRL_nn : 0 ≤ RL :=
    (norm_nonneg (0 : E)).trans (mem_closedBall_zero_iff.mp (hRL (interior_subset hL0)))
  set aK := rK / 2
  set aL := rL / 2
  have haK : 0 < aK := half_pos hrK
  have haL : 0 < aL := half_pos hrL
  have hcbK : closedBall (0 : E) aK ⊆ (K : Set E) :=
    (closedBall_subset_ball (half_lt_self hrK)).trans hballK
  have hcbL : closedBall (0 : E) aL ⊆ (L : Set E) :=
    (closedBall_subset_ball (half_lt_self hrL)).trans hballL
  have hr_bdd : ∀ n, r n ≤ d₀ + 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [hr_lt n]
  set C₁ := (d₀ + 1) * RK / aL
  set C₂ := RL / aK
  have hT_bdd : ∀ n, ‖(T n).toContinuousLinearMap‖ ≤ C₁ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (mul_nonneg (by linarith) hRK_nn) haL.le) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := (aL / ‖x‖) • x
      have hyL : y ∈ (L : Set E) := hcbL (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos haL hxn), div_mul_cancel₀ _ hxn.ne'])
      rcases hTL n ⟨y, hyL, rfl⟩ with ⟨k, hk, hkn⟩
      have hk_norm : ‖k‖ ≤ RK := mem_closedBall_zero_iff.mp (hRK hk)
      have hr_nn : 0 ≤ r n := le_trans zero_le_one (hr_mem n).1
      have hTy_norm : ‖T n y‖ ≤ (d₀ + 1) * RK := by
        change r n • k = T n y at hkn
        rw [← hkn, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
        exact mul_le_mul (hr_bdd n) hk_norm (norm_nonneg k) (by linarith)
      have hscale : ‖T n y‖ = (aL / ‖x‖) * ‖T n x‖ := by
        dsimp only [y]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haL hxn)]
      rw [hscale] at hTy_norm
      have h1 : aL * ‖T n x‖ ≤ (d₀ + 1) * RK * ‖x‖ := by
        have := mul_le_mul_of_nonneg_right hTy_norm hxn.le
        rw [mul_comm (aL / ‖x‖), mul_assoc, div_mul_cancel₀ _ hxn.ne', mul_comm] at this
        linarith
      calc
        ‖(T n).toContinuousLinearMap x‖ = (aL * ‖T n x‖) / aL := by
          change ‖T n x‖ = _; field_simp [haL.ne']
        _ ≤ ((d₀ + 1) * RK * ‖x‖) / aL := div_le_div_of_nonneg_right h1 haL.le
        _ = C₁ * ‖x‖ := by dsimp only [C₁]; ring
  have hTinv_bdd : ∀ n, ‖(T n).symm.toContinuousLinearMap‖ ≤ C₂ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hRL_nn haK.le) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := (aK / ‖x‖) • x
      have hyK : y ∈ (K : Set E) := hcbK (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos haK hxn), div_mul_cancel₀ _ hxn.ne'])
      rcases hKT n hyK with ⟨l, hl, hTl⟩
      have hl_norm : ‖l‖ ≤ RL := mem_closedBall_zero_iff.mp (hRL hl)
      have hS_norm : ‖(T n).symm y‖ ≤ RL := by
        have : (T n).symm y = l := by rw [← hTl, (T n).symm_apply_apply]
        rwa [this]
      have hscale : ‖(T n).symm y‖ = (aK / ‖x‖) * ‖(T n).symm x‖ := by
        dsimp only [y]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haK hxn)]
      rw [hscale] at hS_norm
      have h1 : aK * ‖(T n).symm x‖ ≤ RL * ‖x‖ := by
        have := mul_le_mul_of_nonneg_right hS_norm hxn.le
        rw [mul_comm (aK / ‖x‖), mul_assoc, div_mul_cancel₀ _ hxn.ne', mul_comm] at this
        linarith
      calc
        ‖(T n).symm.toContinuousLinearMap x‖ = (aK * ‖(T n).symm x‖) / aK := by
          change ‖(T n).symm x‖ = _; field_simp [haK.ne']
        _ ≤ (RL * ‖x‖) / aK := div_le_div_of_nonneg_right h1 haK.le
        _ = C₂ * ‖x‖ := by dsimp only [C₂]; ring
  let seq : ℕ → (E →L[ℝ] E) × (E →L[ℝ] E) :=
    fun n => ((T n).toContinuousLinearMap, (T n).symm.toContinuousLinearMap)
  have hcomp : IsCompact (closedBall (0 : E →L[ℝ] E) C₁ ×ˢ closedBall (0 : E →L[ℝ] E) C₂) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hmem_seq : ∀ n, seq n ∈ closedBall (0 : E →L[ℝ] E) C₁ ×ˢ closedBall (0 : E →L[ℝ] E) C₂ :=
    fun n => ⟨mem_closedBall_zero_iff.mpr (hT_bdd n), mem_closedBall_zero_iff.mpr (hTinv_bdd n)⟩
  obtain ⟨⟨A, B⟩, _, φ, hφ_mono, htend⟩ := hcomp.tendsto_subseq hmem_seq
  have htA : Tendsto (fun n => (T (φ n)).toContinuousLinearMap) atTop (𝓝 A) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have htB : Tendsto (fun n => (T (φ n)).symm.toContinuousLinearMap) atTop (𝓝 B) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hAB : ∀ x, A (B x) = x := fun x => by
    have hBx : Tendsto (fun n => (T (φ n)).symm.toContinuousLinearMap x) atTop (𝓝 (B x)) :=
      (ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto.comp htB
    have hcomp_t : Tendsto (fun n =>
      (T (φ n)).toContinuousLinearMap ((T (φ n)).symm.toContinuousLinearMap x))
        atTop (𝓝 (A (B x))) := tendsto_clm_apply htA hBx
    have hconst : (fun n =>
      (T (φ n)).toContinuousLinearMap ((T (φ n)).symm.toContinuousLinearMap x)) =
        fun _ => x := funext fun n => (T (φ n)).apply_symm_apply x
    rw [hconst] at hcomp_t
    exact tendsto_nhds_unique hcomp_t tendsto_const_nhds
  have hBA : ∀ x, B (A x) = x := fun x => by
    have hAx : Tendsto (fun n => (T (φ n)).toContinuousLinearMap x) atTop (𝓝 (A x)) :=
      (ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto.comp htA
    have hcomp_t : Tendsto (fun n =>
      (T (φ n)).symm.toContinuousLinearMap ((T (φ n)).toContinuousLinearMap x))
        atTop (𝓝 (B (A x))) := tendsto_clm_apply htB hAx
    have hconst : (fun n =>
      (T (φ n)).symm.toContinuousLinearMap ((T (φ n)).toContinuousLinearMap x)) =
        fun _ => x := funext fun n => (T (φ n)).symm_apply_apply x
    rw [hconst] at hcomp_t
    exact tendsto_nhds_unique hcomp_t tendsto_const_nhds
  let Teq : E ≃ₗ[ℝ] E :=
    { toFun := A, invFun := B, left_inv := hBA, right_inv := hAB,
      map_add' := A.map_add, map_smul' := A.map_smul }
  have htr : Tendsto (fun n => r (φ n)) atTop (𝓝 d₀) := by
    have ht_zero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have ht_upper : Tendsto (fun n : ℕ => d₀ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 d₀) := by
      simpa [add_zero] using (tendsto_const_nhds (x := d₀)).add ht_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_upper
      (fun n => csInf_le (bddBelow_banachMazurSet _ _) (hr_mem (φ n)))
      (fun n => (hr_lt (φ n)).le)
  refine ⟨Teq, ?_, ?_⟩
  · intro x hx
    refine ⟨B x, ?_, hAB x⟩
    have hBx_mem : ∀ n, (T (φ n)).symm x ∈ (L : Set E) := fun n => by
      rcases hKT (φ n) hx with ⟨l, hl, hTl⟩
      have : (T (φ n)).symm x = l := by rw [← hTl, (T (φ n)).symm_apply_apply]
      rwa [this]
    have htBx : Tendsto (fun n => (T (φ n)).symm x) atTop (𝓝 (B x)) :=
      (ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto.comp htB
    exact L.isClosed.mem_of_tendsto htBx (Filter.Eventually.of_forall hBx_mem)
  · rintro _ ⟨y, hy, rfl⟩
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one hd₀_ge1
    refine ⟨d₀⁻¹ • A y, ?_,
      by dsimp only; rw [smul_smul, mul_inv_cancel₀ hd₀_pos.ne', one_smul]; rfl⟩
    have hmem_n : ∀ n, (r (φ n))⁻¹ • T (φ n) y ∈ (K : Set E) := fun n => by
      rcases hTL (φ n) ⟨y, hy, rfl⟩ with ⟨k, hk, hkn⟩
      have hrpos : 0 < r (φ n) := lt_of_lt_of_le zero_lt_one (hr_mem (φ n)).1
      change r (φ n) • k = T (φ n) y at hkn
      rw [← hkn, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
      exact hk
    have ht_inv : Tendsto (fun n => (r (φ n))⁻¹ • T (φ n) y) atTop (𝓝 (d₀⁻¹ • A y)) :=
      (htr.inv₀ hd₀_pos.ne').smul
        ((ContinuousLinearMap.apply ℝ E y).continuous.continuousAt.tendsto.comp htA)
    exact K.isClosed.mem_of_tendsto ht_inv (Filter.Eventually.of_forall hmem_n)

/-- **Attainment of Affine Banach–Mazur Distance:**
if `K, L : ConvexBody E` have nonempty interiors, then `affineBanachMazurDist K L` is attained
by an actual linear equivalence `T : E ≃ₗ[ℝ] E` and centers `x, y ∈ E`. -/
theorem affineBanachMazurDist_attained [FiniteDimensional ℝ E]
    (K L : ConvexBody E)
    (hKint : (interior (K : Set E)).Nonempty) (hLint : (interior (L : Set E)).Nonempty) :
    ∃ (T : E ≃ₗ[ℝ] E) (x y : E),
      (fun z => z - x) '' (K : Set E) ⊆ T '' ((fun z => z - y) '' (L : Set E)) ∧
      T '' ((fun z => z - y) '' (L : Set E)) ⊆
        affineBanachMazurDist (K : Set E) (L : Set E) • ((fun z => z - x) '' (K : Set E)) := by
  have hne := affineBanachMazurSet_nonempty hKint K.isBounded hLint L.isBounded
  set d₀ := affineBanachMazurDist (K : Set E) (L : Set E)
  have hd₀_ge1 : 1 ≤ d₀ := one_le_affineBanachMazurDist hne
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one hd₀_ge1
  have hcenter_mem : ∀ {r : ℝ} {T : E ≃ₗ[ℝ] E} {x y : E},
      1 < r →
      (fun z => z - x) '' (K : Set E) ⊆ T '' ((fun z => z - y) '' (L : Set E)) →
      T '' ((fun z => z - y) '' (L : Set E)) ⊆ r • ((fun z => z - x) '' (K : Set E)) →
      x ∈ (K : Set E) ∧ y ∈ (L : Set E) := by
    intro r T x y hr1 h1 h2
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    have hKsub : (fun z => z - x) '' (K : Set E) ⊆ r • ((fun z => z - x) '' (K : Set E)) :=
      h1.trans h2
    have h0_Kx : (0 : E) ∈ (fun z => z - x) '' (K : Set E) := by
      obtain ⟨k₀, hk₀⟩ := K.nonempty
      have hpow : ∀ m : ℕ, (r⁻¹) ^ m • (k₀ - x) ∈ (fun z => z - x) '' (K : Set E) := by
        intro m
        induction m with
        | zero =>
          simp only [pow_zero, one_smul]
          exact ⟨k₀, hk₀, rfl⟩
        | succ m ihm =>
          rcases hKsub ihm with ⟨w, hw, hw_eq⟩
          have heq : (r⁻¹) ^ (m + 1) • (k₀ - x) = w := by
            have h1' : r • w = (r⁻¹) ^ m • (k₀ - x) := hw_eq
            calc
              (r⁻¹) ^ (m + 1) • (k₀ - x) = r⁻¹ • ((r⁻¹) ^ m • (k₀ - x)) := by
                rw [pow_succ', mul_smul]
              _ = r⁻¹ • (r • w) := by rw [← h1']
              _ = w := by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
          rwa [heq]
      have htend : Tendsto (fun m : ℕ => (r⁻¹) ^ m • (k₀ - x)) atTop (𝓝 (0 : E)) := by
        have hlt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
        have h0 : Tendsto (fun m : ℕ => (r⁻¹) ^ m) atTop (𝓝 (0 : ℝ)) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr_pos.le) hlt1
        simpa using h0.smul_const (k₀ - x)
      have hcl : IsClosed ((fun z => z - x) '' (K : Set E)) :=
        (K.isCompact.image (continuous_id.sub continuous_const)).isClosed
      exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall hpow)
    have hxK : x ∈ (K : Set E) := by
      rcases h0_Kx with ⟨z, hz, hzx⟩
      have : z = x := sub_eq_zero.mp hzx
      rwa [← this]
    have hyL : y ∈ (L : Set E) := by
      rcases h1 h0_Kx with ⟨_, ⟨z, hz, rfl⟩, hTz⟩
      have : z - y = 0 := T.injective (by rw [map_zero]; exact hTz)
      have hzy : z = y := sub_eq_zero.mp this
      rwa [← hzy]
    exact ⟨hxK, hyL⟩
  have hex_seq : ∀ n : ℕ, ∃ r ∈ affineBanachMazurSet (K : Set E) (L : Set E),
      1 < r ∧ r < d₀ + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨r₀, hr₀, hr₀_lt⟩ :=
      Real.lt_sInf_add_pos hne (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
    by_cases h1 : 1 < r₀
    · refine ⟨r₀, hr₀, h1, hr₀_lt.trans (by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
          rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
        change sInf (affineBanachMazurSet (K : Set E) (L : Set E)) + 1 / (2 * ((n : ℝ) + 1)) <
          sInf (affineBanachMazurSet (K : Set E) (L : Set E)) + 1 / ((n : ℝ) + 1)
        linarith)⟩
    · have hr₀1 : r₀ = 1 := le_antisymm (not_lt.mp h1) hr₀.1
      set ε := 1 / (2 * ((n : ℝ) + 1))
      have hε : 0 < ε := by positivity
      rcases hr₀ with ⟨_, T, x, y, hsub1, hsub2⟩
      obtain ⟨k₀, hk₀⟩ := K.nonempty
      rcases hsub1 ⟨k₀, hk₀, rfl⟩ with ⟨_, ⟨l₀, hl₀, rfl⟩, hkl⟩
      dsimp only at hkl
      have h1ε : (1 + ε) ∈ affineBanachMazurSet (K : Set E) (L : Set E) := by
        refine ⟨by linarith, T, k₀, l₀, ?_, ?_⟩
        · rintro _ ⟨k, hk, rfl⟩
          rcases hsub1 ⟨k, hk, rfl⟩ with ⟨_, ⟨l, hl, rfl⟩, hTkl⟩
          dsimp only at hTkl
          refine ⟨l - l₀, ⟨l, hl, rfl⟩, ?_⟩
          have hsub : l - l₀ = (l - y) - (l₀ - y) := by abel
          dsimp only
          rw [hsub, map_sub, hTkl, hkl]; abel
        · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
          rcases hsub2 ⟨l - y, ⟨l, hl, rfl⟩, rfl⟩ with ⟨_, ⟨k, hk, rfl⟩, hTlk⟩
          dsimp only at hTlk
          rw [hr₀1, one_smul] at hTlk
          have hTll : T (l - l₀) = k - k₀ := by
            have hsub : l - l₀ = (l - y) - (l₀ - y) := by abel
            rw [hsub, map_sub, ← hTlk, hkl]; abel
          have hmem_conv : (1 + ε)⁻¹ • (k - k₀) ∈ (fun z => z - k₀) '' (K : Set E) := by
            have hconv := K.convex hk hk₀ (a := (1 + ε)⁻¹) (b := 1 - (1 + ε)⁻¹)
              (inv_nonneg.mpr (by linarith))
              (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
              (add_sub_cancel _ _)
            refine ⟨(1 + ε)⁻¹ • k + (1 - (1 + ε)⁻¹) • k₀, hconv, ?_⟩
            dsimp only
            rw [sub_smul, one_smul, smul_sub]; abel
          refine ⟨(1 + ε)⁻¹ • (k - k₀), hmem_conv, ?_⟩
          change (1 + ε) • ((1 + ε)⁻¹ • (k - k₀)) = T (l - l₀)
          rw [hTll, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      refine ⟨1 + ε, h1ε, by linarith, ?_⟩
      have hlt_eps : ε < 1 / ((n : ℝ) + 1) := by
        dsimp only [ε]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
      linarith
  choose r hr_mem hr_gt1 hr_lt using hex_seq
  have hex_data : ∀ n : ℕ, ∃ (T : E ≃ₗ[ℝ] E) (x y : E),
      (fun z => z - x) '' (K : Set E) ⊆ T '' ((fun z => z - y) '' (L : Set E)) ∧
      T '' ((fun z => z - y) '' (L : Set E)) ⊆ r n • ((fun z => z - x) '' (K : Set E)) :=
    fun n => (hr_mem n).2
  choose T x y hsub1 hsub2 using hex_data
  have hxy_mem : ∀ n, x n ∈ (K : Set E) ∧ y n ∈ (L : Set E) :=
    fun n => hcenter_mem (hr_gt1 n) (hsub1 n) (hsub2 n)
  obtain ⟨cK, hcK⟩ := hKint
  obtain ⟨cL, hcL⟩ := hLint
  obtain ⟨rK, hrK, hballK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcK)
  obtain ⟨rL, hrL, hballL⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcL)
  set DK : ℝ := Metric.diam (K : Set E)
  set DL : ℝ := Metric.diam (L : Set E)
  set aK := rK / 2
  set aL := rL / 2
  have haK : 0 < aK := half_pos hrK
  have haL : 0 < aL := half_pos hrL
  have hr_bdd : ∀ n, r n ≤ d₀ + 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [hr_lt n]
  set C₁ := (d₀ + 1) * DK / aL
  set C₂ := DL / aK
  have hT_bdd : ∀ n, ‖(T n).toContinuousLinearMap‖ ≤ C₁ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (mul_nonneg (by linarith) Metric.diam_nonneg) haL.le) fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : E := (aL / ‖w‖) • w
      have hu_norm : ‖u‖ = aL := by
        dsimp only [u];
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haL hwn), div_mul_cancel₀ _ hwn.ne']
      have hcL_mem : cL ∈ (L : Set E) := interior_subset hcL
      have hcu_mem : cL + u ∈ (L : Set E) := hballL (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]; exact half_lt_self hrL)
      rcases hsub2 n ⟨cL - y n, ⟨cL, hcL_mem, rfl⟩, rfl⟩ with ⟨_, ⟨k₁, hk₁, rfl⟩, h1⟩
      rcases hsub2 n ⟨(cL + u) - y n, ⟨cL + u, hcu_mem, rfl⟩, rfl⟩ with ⟨_, ⟨k₂, hk₂, rfl⟩, h2⟩
      have hTu : T n u = r n • (k₂ - k₁) := by
        have hdiff : u = ((cL + u) - y n) - (cL - y n) := by abel
        rw [hdiff, map_sub]
        change r n • (k₁ - x n) = T n (cL - y n) at h1
        change r n • (k₂ - x n) = T n (cL + u - y n) at h2
        rw [← h1, ← h2, ← smul_sub]
        congr 1; abel
      have hk_dist : ‖k₂ - k₁‖ ≤ DK := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem K.isBounded hk₂ hk₁
      have hTu_norm : ‖T n u‖ ≤ (d₀ + 1) * DK := by
        rw [hTu, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one (hr_gt1 n))]
        exact mul_le_mul (hr_bdd n) hk_dist (norm_nonneg _) (by linarith)
      have hscale : ‖T n u‖ = (aL / ‖w‖) * ‖T n w‖ := by
        dsimp only [u]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haL hwn)]
      rw [hscale] at hTu_norm
      have hmul : aL * ‖T n w‖ ≤ (d₀ + 1) * DK * ‖w‖ := by
        have := mul_le_mul_of_nonneg_right hTu_norm hwn.le
        rw [mul_comm (aL / ‖w‖), mul_assoc, div_mul_cancel₀ _ hwn.ne', mul_comm] at this
        linarith
      calc
        ‖(T n).toContinuousLinearMap w‖ = (aL * ‖T n w‖) / aL := by
          change ‖T n w‖ = _; field_simp [haL.ne']
        _ ≤ ((d₀ + 1) * DK * ‖w‖) / aL := div_le_div_of_nonneg_right hmul haL.le
        _ = C₁ * ‖w‖ := by dsimp only [C₁]; ring
  have hTinv_bdd : ∀ n, ‖(T n).symm.toContinuousLinearMap‖ ≤ C₂ := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg Metric.diam_nonneg haK.le) fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : E := (aK / ‖w‖) • w
      have hu_norm : ‖u‖ = aK := by
        dsimp only [u];
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haK hwn), div_mul_cancel₀ _ hwn.ne']
      have hcK_mem : cK ∈ (K : Set E) := interior_subset hcK
      have hcu_mem : cK + u ∈ (K : Set E) := hballK (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]; exact half_lt_self hrK)
      rcases hsub1 n ⟨cK, hcK_mem, rfl⟩ with ⟨_, ⟨l₁, hl₁, rfl⟩, h1⟩
      rcases hsub1 n ⟨cK + u, hcu_mem, rfl⟩ with ⟨_, ⟨l₂, hl₂, rfl⟩, h2⟩
      dsimp only at h1 h2
      have hSu : (T n).symm u = l₂ - l₁ := by
        have hdiff : u = ((cK + u) - x n) - (cK - x n) := by abel
        rw [hdiff, map_sub]
        have h1' : (T n).symm (cK - x n) = l₁ - y n := by rw [← h1, (T n).symm_apply_apply]
        have h2' : (T n).symm ((cK + u) - x n) = l₂ - y n := by rw [← h2, (T n).symm_apply_apply]
        rw [h1', h2']; abel
      have hl_dist : ‖l₂ - l₁‖ ≤ DL := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem L.isBounded hl₂ hl₁
      have hSu_norm : ‖(T n).symm u‖ ≤ DL := by rwa [hSu]
      have hscale : ‖(T n).symm u‖ = (aK / ‖w‖) * ‖(T n).symm w‖ := by
        dsimp only [u]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos haK hwn)]
      rw [hscale] at hSu_norm
      have hmul : aK * ‖(T n).symm w‖ ≤ DL * ‖w‖ := by
        have := mul_le_mul_of_nonneg_right hSu_norm hwn.le
        rw [mul_comm (aK / ‖w‖), mul_assoc, div_mul_cancel₀ _ hwn.ne', mul_comm] at this
        linarith
      calc
        ‖(T n).symm.toContinuousLinearMap w‖ = (aK * ‖(T n).symm w‖) / aK := by
          change ‖(T n).symm w‖ = _; field_simp [haK.ne']
        _ ≤ (DL * ‖w‖) / aK := div_le_div_of_nonneg_right hmul haK.le
        _ = C₂ * ‖w‖ := by dsimp only [C₂]; ring
  let seq : ℕ → ((E →L[ℝ] E) × (E →L[ℝ] E)) × (E × E) :=
    fun n => (((T n).toContinuousLinearMap, (T n).symm.toContinuousLinearMap), (x n, y n))
  have hcomp : IsCompact ((closedBall (0 : E →L[ℝ] E) C₁ ×ˢ closedBall (0 : E →L[ℝ] E) C₂) ×ˢ
      ((K : Set E) ×ˢ (L : Set E))) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (K.isCompact.prod L.isCompact)
  have hmem_seq : ∀ n, seq n ∈ (closedBall (0 : E →L[ℝ] E) C₁ ×ˢ closedBall (0 : E →L[ℝ] E) C₂) ×ˢ
      ((K : Set E) ×ˢ (L : Set E)) :=
    fun n => ⟨⟨mem_closedBall_zero_iff.mpr (hT_bdd n), mem_closedBall_zero_iff.mpr (hTinv_bdd n)⟩,
      ⟨(hxy_mem n).1, (hxy_mem n).2⟩⟩
  obtain ⟨⟨⟨A, B⟩, ⟨x₀, y₀⟩⟩, _, φ, hφ_mono, htend⟩ := hcomp.tendsto_subseq hmem_seq
  have htA : Tendsto (fun n => (T (φ n)).toContinuousLinearMap) atTop (𝓝 A) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp htend
  have htB : Tendsto (fun n => (T (φ n)).symm.toContinuousLinearMap) atTop (𝓝 B) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp htend
  have htx : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have hty : Tendsto (fun n => y (φ n)) atTop (𝓝 y₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  have hAB : ∀ w, A (B w) = w := fun w => by
    have hBw : Tendsto (fun n => (T (φ n)).symm.toContinuousLinearMap w) atTop (𝓝 (B w)) :=
      (ContinuousLinearMap.apply ℝ E w).continuous.continuousAt.tendsto.comp htB
    have hcomp_t := tendsto_clm_apply htA hBw
    have hconst : (fun n =>
      (T (φ n)).toContinuousLinearMap ((T (φ n)).symm.toContinuousLinearMap w)) =
        fun _ => w := funext fun n => (T (φ n)).apply_symm_apply w
    rw [hconst] at hcomp_t
    exact tendsto_nhds_unique hcomp_t tendsto_const_nhds
  have hBA : ∀ w, B (A w) = w := fun w => by
    have hAw : Tendsto (fun n => (T (φ n)).toContinuousLinearMap w) atTop (𝓝 (A w)) :=
      (ContinuousLinearMap.apply ℝ E w).continuous.continuousAt.tendsto.comp htA
    have hcomp_t := tendsto_clm_apply htB hAw
    have hconst : (fun n =>
      (T (φ n)).symm.toContinuousLinearMap ((T (φ n)).toContinuousLinearMap w)) =
        fun _ => w := funext fun n => (T (φ n)).symm_apply_apply w
    rw [hconst] at hcomp_t
    exact tendsto_nhds_unique hcomp_t tendsto_const_nhds
  let Teq : E ≃ₗ[ℝ] E :=
    { toFun := A, invFun := B, left_inv := hBA, right_inv := hAB,
      map_add' := A.map_add, map_smul' := A.map_smul }
  have htr : Tendsto (fun n => r (φ n)) atTop (𝓝 d₀) := by
    have ht_zero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have ht_upper : Tendsto (fun n : ℕ => d₀ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 d₀) := by
      simpa [add_zero] using (tendsto_const_nhds (x := d₀)).add ht_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_upper
      (fun n => csInf_le (bddBelow_affineBanachMazurSet _ _) (hr_mem (φ n)))
      (fun n => (hr_lt (φ n)).le)
  refine ⟨Teq, x₀, y₀, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨B (k - x₀), ⟨B (k - x₀) + y₀, ?_, add_sub_cancel_right _ _⟩, hAB (k - x₀)⟩
    have hmem_n : ∀ n, (T (φ n)).symm (k - x (φ n)) + y (φ n) ∈ (L : Set E) := fun n => by
      rcases hsub1 (φ n) ⟨k, hk, rfl⟩ with ⟨_, ⟨l, hl, rfl⟩, hTl⟩
      dsimp only at hTl
      have : (T (φ n)).symm (k - x (φ n)) = l - y (φ n) := by
        rw [← hTl, (T (φ n)).symm_apply_apply]
      rw [this, sub_add_cancel]
      exact hl
    have ht_arg : Tendsto (fun n => k - x (φ n)) atTop (𝓝 (k - x₀)) := tendsto_const_nhds.sub htx
    have ht_B := tendsto_clm_apply htB ht_arg
    exact L.isClosed.mem_of_tendsto (ht_B.add hty) (Filter.Eventually.of_forall hmem_n)
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨d₀⁻¹ • A (l - y₀), ⟨d₀⁻¹ • A (l - y₀) + x₀, ?_, add_sub_cancel_right _ _⟩,
      by dsimp only; rw [smul_smul, mul_inv_cancel₀ hd₀_pos.ne', one_smul]; rfl⟩
    have hmem_n : ∀ n, (r (φ n))⁻¹ • T (φ n) (l - y (φ n)) + x (φ n) ∈ (K : Set E) := fun n => by
      rcases hsub2 (φ n) ⟨l - y (φ n), ⟨l, hl, rfl⟩, rfl⟩ with ⟨_, ⟨k, hk, rfl⟩, hTk⟩
      have hrpos : 0 < r (φ n) := lt_trans zero_lt_one (hr_gt1 (φ n))
      change r (φ n) • (k - x (φ n)) = T (φ n) (l - y (φ n)) at hTk
      rw [← hTk, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul, sub_add_cancel]
      exact hk
    have ht_arg : Tendsto (fun n => l - y (φ n)) atTop (𝓝 (l - y₀)) := tendsto_const_nhds.sub hty
    have ht_A := tendsto_clm_apply htA ht_arg
    have ht_all := ((htr.inv₀ hd₀_pos.ne').smul ht_A).add htx
    exact K.isClosed.mem_of_tendsto ht_all (Filter.Eventually.of_forall hmem_n)

/-- Helper: evaluation `K ↦ supportFn K u` is continuous on `ConvexBody E`. -/
private lemma continuous_supportFn_eval [FiniteDimensional ℝ E] (u : E) :
    Continuous (fun B : ConvexBody E => supportFn B u) := by
  by_cases hu : u = 0
  · simp only [hu, supportFn_zero]; exact continuous_const
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine (LipschitzWith.of_dist_le_mul (K := ⟨‖u‖, norm_nonneg u⟩) fun A B => ?_).continuous
    rw [Real.dist_eq]
    let u₁ : E := ‖u‖⁻¹ • u
    have hu₁ : ‖u₁‖ ≤ 1 := by
      dsimp only [u₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
    have hu_eq : u = ‖u‖ • u₁ := by
      dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
    calc
      |supportFn A u - supportFn B u|
        = |‖u‖ * supportFn A u₁ - ‖u‖ * supportFn B u₁| := by
            conv_lhs => rw [hu_eq, supportFn_smul A hun.le, supportFn_smul B hun.le]
      _ = ‖u‖ * |supportFn A u₁ - supportFn B u₁| := by
            rw [← mul_sub, abs_mul, abs_of_pos hun]
      _ ≤ ‖u‖ * dist A B :=
            mul_le_mul_of_nonneg_left
              ((dist_le_iff_supportFn_sub_le dist_nonneg).mp le_rfl u₁ hu₁) hun.le

/-- Helper: Hausdorff convergence of bodies containing `closedBall 0 1` implies Banach–Mazur
distance converges to `1`. -/
lemma tendsto_banachMazurDist_one_of_tendsto_convexBody [FiniteDimensional ℝ E]
    {K : ℕ → ConvexBody E} {K₀ : ConvexBody E}
    (hB : ∀ n, closedBall (0 : E) 1 ⊆ (K n : Set E))
    (hB₀ : closedBall (0 : E) 1 ⊆ (K₀ : Set E))
    (htend : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => banachMazurDist (K n : Set E) (K₀ : Set E)) atTop (𝓝 1) := by
  have hle : ∀ n, banachMazurDist (K n : Set E) (K₀ : Set E) ≤ (1 + dist (K n) K₀) ^ 2 :=
    fun n => by
    set δ := dist (K n) K₀
    have hδ : 0 ≤ δ := dist_nonneg
    have h1δ : 1 ≤ 1 + δ := by linarith
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hsub1 : (K n : Set E) ⊆ (1 + δ) • (K₀ : Set E) := by
      have hsup : ∀ u : E, supportFn (K n) u ≤ supportFn ((1 + δ) • K₀) u := fun u => by
        rw [supportFn_body_smul K₀ h1δ_pos.le]
        by_cases hu : u = 0
        · simp [hu]
        · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
          let u₁ : E := ‖u‖⁻¹ • u
          have hu₁ : ‖u₁‖ = 1 := by
            dsimp only [u₁]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
          have hu_eq : u = ‖u‖ • u₁ := by
            dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
          rw [hu_eq, supportFn_smul (K n) hun.le, supportFn_smul K₀ hun.le, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ hun.le
          have hdiff : |supportFn (K n) u₁ - supportFn K₀ u₁| ≤ δ :=
            (dist_le_iff_supportFn_sub_le dist_nonneg).mp le_rfl u₁ hu₁.le
          have hge1 : 1 ≤ supportFn K₀ u₁ := by
            have := inner_le_supportFn (hB₀ (mem_closedBall_zero_iff.mpr hu₁.le)) u₁
            rwa [real_inner_self_eq_norm_sq, hu₁, one_pow] at this
          have hmul : δ ≤ δ * supportFn K₀ u₁ := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left hge1 hδ
          linarith [(abs_le.mp hdiff).2]
      have := (supportFn_le_iff_subset (K := K n) (L := (1 + δ) • K₀)).mp hsup
      simpa [ConvexBody.coe_smul] using this
    have hsub2 : (K₀ : Set E) ⊆ (1 + δ) • (K n : Set E) := by
      have hsup : ∀ u : E, supportFn K₀ u ≤ supportFn ((1 + δ) • K n) u := fun u => by
        rw [supportFn_body_smul (K n) h1δ_pos.le]
        by_cases hu : u = 0
        · simp [hu]
        · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
          let u₁ : E := ‖u‖⁻¹ • u
          have hu₁ : ‖u₁‖ = 1 := by
            dsimp only [u₁]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
          have hu_eq : u = ‖u‖ • u₁ := by
            dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
          rw [hu_eq, supportFn_smul K₀ hun.le, supportFn_smul (K n) hun.le, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ hun.le
          have hdiff : |supportFn (K n) u₁ - supportFn K₀ u₁| ≤ δ :=
            (dist_le_iff_supportFn_sub_le dist_nonneg).mp le_rfl u₁ hu₁.le
          have hge1 : 1 ≤ supportFn (K n) u₁ := by
            have := inner_le_supportFn (hB n (mem_closedBall_zero_iff.mpr hu₁.le)) u₁
            rwa [real_inner_self_eq_norm_sq, hu₁, one_pow] at this
          have hmul : δ ≤ δ * supportFn (K n) u₁ := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left hge1 hδ
          linarith [(abs_le.mp hdiff).1]
      have := (supportFn_le_iff_subset (K := K₀) (L := (1 + δ) • K n)).mp hsup
      simpa [ConvexBody.coe_smul] using this
    have hmem : (1 + δ) ^ 2 ∈ banachMazurSet (K n : Set E) (K₀ : Set E) := by
      have himg : (LinearEquiv.smulOfNeZero ℝ E (1 + δ) h1δ_pos.ne') '' (K₀ : Set E) =
          (1 + δ) • (K₀ : Set E) := by
        ext x; simp [mem_smul_set]
      refine ⟨by nlinarith, LinearEquiv.smulOfNeZero ℝ E (1 + δ) h1δ_pos.ne', ?_, ?_⟩
      · rwa [himg]
      · rw [himg]
        calc
          (1 + δ) • (K₀ : Set E) ⊆ (1 + δ) • ((1 + δ) • (K n : Set E)) := Set.smul_set_mono hsub2
          _ = (1 + δ) ^ 2 • (K n : Set E) := by rw [smul_smul, sq]
    exact csInf_le (bddBelow_banachMazurSet _ _) hmem
  have hge : ∀ n, 1 ≤ banachMazurDist (K n : Set E) (K₀ : Set E) := fun n => by
    have h0n : (0 : E) ∈ interior (K n : Set E) :=
      mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall.trans (hB n), isOpen_ball,
        mem_ball_self zero_lt_one⟩
    have h00 : (0 : E) ∈ interior (K₀ : Set E) :=
      mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall.trans hB₀, isOpen_ball,
        mem_ball_self zero_lt_one⟩
    exact one_le_banachMazurDist (banachMazurSet_nonempty h0n (K n).isBounded h00 K₀.isBounded)
  have ht_rhs : Tendsto (fun n => (1 + dist (K n) K₀) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    have hdist : Tendsto (fun n => dist (K n) K₀) atTop (𝓝 (0 : ℝ)) :=
      tendsto_iff_dist_tendsto_zero.mp htend
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdist).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs hge hle

/-- **Compactness of the Origin-Symmetric Banach–Mazur Compactum (Ball, Lecture 4):**
every sequence of origin-symmetric convex bodies `K : ℕ → ConvexBody E` with `0 ∈ interior (K n)`
in dimension `d ≥ 1` has a subsequence converging in linear Banach–Mazur distance to an
origin-symmetric convex body `K₀` with `0 ∈ interior K₀`. -/
theorem exists_subseq_banachMazurDist_tendsto_one [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ℕ → ConvexBody E)
    (hsym : ∀ n, IsOriginSymmetric (K n : Set E))
    (h0 : ∀ n, (0 : E) ∈ interior (K n : Set E)) :
    ∃ (K₀ : ConvexBody E) (φ : ℕ → ℕ),
      IsOriginSymmetric (K₀ : Set E) ∧ (0 : E) ∈ interior (K₀ : Set E) ∧
      StrictMono φ ∧
      Tendsto (fun n => banachMazurDist (K (φ n) : Set E) (K₀ : Set E)) atTop (𝓝 1) := by
  set d := Module.finrank ℝ E
  have hjohn : ∀ n, ∃ T : E ≃ₗ[ℝ] E,
      closedBall (0 : E) 1 ⊆ T '' (K n : Set E) ∧
      T '' (K n : Set E) ⊆ Real.sqrt (d : ℝ) • closedBall (0 : E) 1 := fun n => by
    obtain ⟨T, _, h1, h2⟩ := john_theorem_symmetric (K n) (hsym n) (h0 n)
    exact ⟨T, h1, h2⟩
  choose T hBsub hsubB using hjohn
  let L : ℕ → ConvexBody E := fun n => mapLinear (T n).toContinuousLinearMap (K n)
  have hL_sub : ∀ n, (L n : Set E) ⊆ closedBall (0 : E) (Real.sqrt (d : ℝ)) := fun n x hx => by
    have hx' : x ∈ Real.sqrt (d : ℝ) • closedBall (0 : E) 1 := hsubB n (by simpa [L] using hx)
    rcases hx' with ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  obtain ⟨K₀, _, φ, hφ_mono, htend⟩ :=
    (isCompact_subset_closedBall (E := E) (Real.sqrt (d : ℝ))).tendsto_subseq hL_sub
  have hB_K₀ : closedBall (0 : E) 1 ⊆ (K₀ : Set E) := by
    have hsup : ∀ u : E, supportFn (bodyClosedBall (0 : E) zero_le_one) u ≤ supportFn K₀ u :=
      fun u => by
      have ht_sup : Tendsto (fun n => supportFn (L (φ n)) u) atTop (𝓝 (supportFn K₀ u)) :=
        (continuous_supportFn_eval u).continuousAt.tendsto.comp htend
      exact ge_of_tendsto ht_sup (Filter.Eventually.of_forall fun n =>
        supportFn_mono (by simpa [L, coe_bodyClosedBall] using hBsub (φ n)) u)
    simpa [coe_bodyClosedBall] using
      (supportFn_le_iff_subset (K := bodyClosedBall (0 : E) zero_le_one) (L := K₀)).mp hsup
  have hK₀_sym : IsOriginSymmetric (K₀ : Set E) := by
    rw [isOriginSymmetric_convexBody_iff_supportFn]
    intro u
    have h1 : Tendsto (fun n => supportFn (L (φ n)) (-u)) atTop (𝓝 (supportFn K₀ (-u))) :=
      (continuous_supportFn_eval (-u)).continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun n => supportFn (L (φ n)) u) atTop (𝓝 (supportFn K₀ u)) :=
      (continuous_supportFn_eval u).continuousAt.tendsto.comp htend
    have heq : (fun n => supportFn (L (φ n)) (-u)) = fun n => supportFn (L (φ n)) u := by
      ext n
      exact supportFn_neg_of_isOriginSymmetric
        (by
          rw [coe_mapLinear]
          exact isOriginSymmetric_linearMap_image (T (φ n)).toLinearMap (hsym (φ n))) u
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hK₀_0 : (0 : E) ∈ interior (K₀ : Set E) :=
    mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall.trans hB_K₀, isOpen_ball,
      mem_ball_self zero_lt_one⟩
  have ht_L := tendsto_banachMazurDist_one_of_tendsto_convexBody
    (K := fun n => L (φ n)) (K₀ := K₀)
    (fun n => by simpa [L] using hBsub (φ n)) hB_K₀ htend
  refine ⟨K₀, φ, hK₀_sym, hK₀_0, hφ_mono, ?_⟩
  refine ht_L.congr fun n => ?_
  have hLcoe : (L (φ n) : Set E) = (T (φ n)) '' (K (φ n) : Set E) := coe_mapLinear _ _
  rw [hLcoe]
  exact banachMazurDist_linearEquiv_left (K (φ n) : Set E) (K₀ : Set E) (T (φ n))

/-- **Compactness of the General Affine Banach–Mazur Compactum:**
every sequence of convex bodies `K : ℕ → ConvexBody E` with nonempty interiors in dimension `d ≥ 1`
has a subsequence converging in affine Banach–Mazur distance to a convex body `K₀` with nonempty
interior. -/
theorem exists_subseq_affineBanachMazurDist_tendsto_one [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ℕ → ConvexBody E) (hint : ∀ n, (interior (K n : Set E)).Nonempty) :
    ∃ (K₀ : ConvexBody E) (φ : ℕ → ℕ),
      (interior (K₀ : Set E)).Nonempty ∧ StrictMono φ ∧
      Tendsto (fun n => affineBanachMazurDist (K (φ n) : Set E) (K₀ : Set E)) atTop (𝓝 1) := by
  set d := Module.finrank ℝ E
  have hjohn : ∀ n, ∃ A : E ≃ᵃ[ℝ] E,
      closedBall (0 : E) 1 ⊆ A '' (K n : Set E) ∧
      A '' (K n : Set E) ⊆ (d : ℝ) • closedBall (0 : E) 1 := fun n => by
    obtain ⟨A, _, h1, h2⟩ := john_theorem (K n) (hint n)
    exact ⟨A, h1, h2⟩
  choose A hBsub hsubB using hjohn
  let L : ℕ → ConvexBody E :=
    fun n => mapLinear (A n).linear.toContinuousLinearMap (K n) + bodySingleton ((A n) 0)
  have hL_coe : ∀ n, (L n : Set E) = (A n) '' (K n : Set E) := fun n => by
    ext y
    simp only [L, ConvexBody.coe_add, coe_mapLinear, coe_bodySingleton, Set.mem_add,
      Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      refine ⟨x, hx, ?_⟩
      have h := (A n).map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      change (A n) x = (A n).linear x + (A n) 0
      rw [h, add_comm]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(A n).linear x, ⟨x, hx, rfl⟩, (A n) 0, rfl, ?_⟩
      have h := (A n).map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      change (A n).linear x + (A n) 0 = (A n) x
      rw [h, add_comm]
  have hL_sub : ∀ n, (L n : Set E) ⊆ closedBall (0 : E) (d : ℝ) := fun n x hx => by
    rw [hL_coe n] at hx
    rcases hsubB n hx with ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) (Nat.cast_nonneg d)).trans_eq
      (mul_one _)
  obtain ⟨K₀, _, φ, hφ_mono, htend⟩ :=
    (isCompact_subset_closedBall (E := E) (d : ℝ)).tendsto_subseq hL_sub
  have hB_K₀ : closedBall (0 : E) 1 ⊆ (K₀ : Set E) := by
    have hsup : ∀ u : E, supportFn (bodyClosedBall (0 : E) zero_le_one) u ≤ supportFn K₀ u :=
      fun u => by
      have ht_sup : Tendsto (fun n => supportFn (L (φ n)) u) atTop (𝓝 (supportFn K₀ u)) :=
        (continuous_supportFn_eval u).continuousAt.tendsto.comp htend
      exact ge_of_tendsto ht_sup
        (Filter.Eventually.of_forall fun n =>
          supportFn_mono (by rw [coe_bodyClosedBall, hL_coe]; exact hBsub (φ n)) u)
    simpa [coe_bodyClosedBall] using
      (supportFn_le_iff_subset (K := bodyClosedBall (0 : E) zero_le_one) (L := K₀)).mp hsup
  have hK₀_0 : (0 : E) ∈ interior (K₀ : Set E) :=
    mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall.trans hB_K₀, isOpen_ball,
      mem_ball_self zero_lt_one⟩
  have ht_L := tendsto_banachMazurDist_one_of_tendsto_convexBody
    (K := fun n => L (φ n)) (K₀ := K₀)
    (fun n => by rw [hL_coe]; exact hBsub (φ n)) hB_K₀ htend
  refine ⟨K₀, φ, ⟨0, hK₀_0⟩, hφ_mono, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_L ?_ ?_
  · intro n
    exact one_le_affineBanachMazurDist
      (affineBanachMazurSet_nonempty (hint (φ n)) (K (φ n)).isBounded ⟨0, hK₀_0⟩ K₀.isBounded)
  · intro n
    have h0n : (0 : E) ∈ interior (L (φ n) : Set E) :=
      mem_interior.mpr ⟨ball (0 : E) 1,
        ball_subset_closedBall.trans (by rw [hL_coe]; exact hBsub (φ n)),
        isOpen_ball, mem_ball_self zero_lt_one⟩
    have hne_lin := banachMazurSet_nonempty h0n (L (φ n)).isBounded hK₀_0 K₀.isBounded
    have hle := affineBanachMazurDist_le_banachMazurDist hne_lin
    have haff : affineBanachMazurDist (L (φ n) : Set E) (K₀ : Set E) =
        affineBanachMazurDist (K (φ n) : Set E) (K₀ : Set E) := by
      rw [hL_coe, affineBanachMazurDist_affineEquiv_left]
    rwa [haff] at hle

end BanachMazurCompactum

end

end ConvexGeom
