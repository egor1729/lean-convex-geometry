/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Volume.BrunnMinkowski
public import ConvexGeom.Volume.CoveringNumbers
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Dvoretzky's theorem by volume of contractions

The Minkowski sum of the sets of operators that contract individual directions of a spherical
net lies in a smaller homothet of the full set of contractions. Brunn–Minkowski bounds the
volume of each of those sets. A finer net detects failures of the gauge bound. Its cardinality
contributes a logarithm to the required ambient dimension.

## References

* [B. Klartag and S. Moshe, *A polynomial bound in Dvoretzky's theorem*][klartagmoshe2026], §2.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ConvexGeom

public section

section Operators

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map in `contractionOperators X K` sends each unit vector to a point of gauge at most one.
When `0 ∈ interior K`, these maps send the closed unit ball into `K`. -/
@[expose]
def contractionOperators (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ConvexBody E) :
    Set (X →L[ℝ] E) :=
  {T | ∀ x : X, ‖x‖ = 1 → gauge (K : Set E) (T x) ≤ 1}

private lemma contractionOperators_apply_le {K : ConvexBody E} {T : X →L[ℝ] E}
    (hT : T ∈ contractionOperators X K) (x : X) :
    gauge (K : Set E) (T x) ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have h := hT (‖x‖⁻¹ • x) hz
  rw [map_smul, gauge_smul_of_nonneg (inv_nonneg.mpr hn.le), smul_eq_mul] at h
  exact (inv_mul_le_one₀ hn).mp h

private lemma isClosed_contractionOperators (K : ConvexBody E)
    (h0 : (K : Set E) ∈ 𝓝 (0 : E)) : IsClosed (contractionOperators X K) := by
  have hEq : contractionOperators X K =
      ⋂ x : {x : X // ‖x‖ = 1}, {T : X →L[ℝ] E | gauge (K : Set E) (T x) ≤ 1} := by
    ext T
    simp [contractionOperators]
  rw [hEq]
  exact isClosed_iInter fun x =>
    isClosed_le ((continuous_gauge K.convex h0).comp
      (ContinuousLinearMap.apply ℝ E x.val).continuous)
      continuous_const

private lemma isCompact_contractionOperators [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (K : ConvexBody E) (h0 : (K : Set E) ∈ 𝓝 (0 : E)) : IsCompact (contractionOperators X K) := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_contractionOperators K h0, ?_⟩
  refine (Metric.isBounded_closedBall (x := (0 : X →L[ℝ] E)) (r := max R 0)).subset ?_
  intro T hT
  refine mem_closedBall_zero_iff.mpr
    (ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _) ?_)
  intro x hx
  have h := (gauge_le_one_iff_mem_closure K.convex h0).mp (hT x hx)
  rw [K.isClosed.closure_eq] at h
  exact (mem_closedBall_zero_iff.mp (hR h)).trans (le_max_left _ _)

private lemma measure_contractionOperators_pos
    [MeasurableSpace (X →L[ℝ] E)]
    (μ : Measure (X →L[ℝ] E)) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (h0 : (K : Set E) ∈ 𝓝 (0 : E)) :
    0 < μ (contractionOperators X K) := by
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp h0
  refine (measure_ball_pos μ (0 : X →L[ℝ] E) hr).trans_le (measure_mono ?_)
  intro T hT x hx
  apply gauge_le_one_of_mem (hrK (mem_ball_zero_iff.mpr ?_))
  exact (T.le_opNorm x).trans_lt (by simpa [hx] using mem_ball_zero_iff.mp hT)

private lemma gauge_sum_contraction_le (K : ConvexBody E) (h0 : (K : Set E) ∈ 𝓝 (0 : E))
    {ι : Type*} (s : Finset ι) {A : ι → Set (X →L[ℝ] E)} {b : ι → ℝ} (x : X)
    (hA : ∀ i ∈ s, ∀ T ∈ A i, gauge (K : Set E) (T x) ≤ b i)
    {T : X →L[ℝ] E} (hT : T ∈ ∑ i ∈ s, A i) :
    gauge (K : Set E) (T x) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have hzero : T = 0 := by simpa using hT
    subst T
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at hT ⊢
    obtain ⟨P, hP, Q, hQ, rfl⟩ := hT
    rw [add_apply]
    exact (gauge_add_le K.convex (absorbent_nhds_zero h0) _ _).trans
      (add_le_add (hA i (Finset.mem_insert_self i s) P hP)
        (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) hQ))

end Operators

section EuclideanDomain

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma two_mul_gauge_contraction_le {K : ConvexBody E} (h0 : (K : Set E) ∈ 𝓝 (0 : E))
    {T : X →L[ℝ] E} (hT : T ∈ contractionOperators X K) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 * gauge (K : Set E) (T x) ≤ gauge (K : Set E) (T y) + 1 + dist x y ^ 2 := by
  have hnorm : ‖(2 : ℝ) • x - y‖ ≤ 1 + dist x y ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [dist_eq_norm]
    have hs : ‖(2 : ℝ) • x - y‖ ^ 2 = 1 + 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, norm_sub_sq_real, hx, hy]
      norm_num
      ring
    rw [hs]
    nlinarith [sq_nonneg (‖x - y‖ ^ 2)]
  have hdecomp : T ((2 : ℝ) • x) = T y + T ((2 : ℝ) • x - y) := by rw [map_sub, add_sub_cancel]
  calc
    _ = gauge (K : Set E) (T ((2 : ℝ) • x)) := by
      rw [map_smul, gauge_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
    _ ≤ gauge (K : Set E) (T y) + gauge (K : Set E) (T ((2 : ℝ) • x - y)) := by
      rw [hdecomp]
      exact gauge_add_le K.convex (absorbent_nhds_zero h0) _ _
    _ ≤ _ := by linarith [(contractionOperators_apply_le hT ((2 : ℝ) • x - y)).trans hnorm]

private def shortContractions (K : ConvexBody E) (t : ℝ) (v : X) : Set (X →L[ℝ] E) :=
  {T ∈ contractionOperators X K | gauge (K : Set E) (T v) ≤ t}

private lemma isCompact_shortContractions [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (h0 : (K : Set E) ∈ 𝓝 (0 : E)) (t : ℝ) (v : X) :
    IsCompact (shortContractions K t v) :=
  (isCompact_contractionOperators K h0).inter_right
    (isClosed_le ((continuous_gauge K.convex h0).comp (ContinuousLinearMap.apply ℝ E v).continuous)
      continuous_const)

private lemma shortContractions_nonempty {K : ConvexBody E} {t : ℝ} (ht : 0 ≤ t) (v : X) :
    (shortContractions K t v).Nonempty :=
  ⟨0, by simp [shortContractions, contractionOperators, ht]⟩

private lemma measure_shortContractions_eq [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    [MeasurableSpace (X →L[ℝ] E)] [BorelSpace (X →L[ℝ] E)]
    (μ : Measure (X →L[ℝ] E)) [μ.IsAddHaarMeasure] (K : ConvexBody E) (t : ℝ)
    {v w : X} (hvw : ‖v‖ = ‖w‖) :
    μ (shortContractions K t v) = μ (shortContractions K t w) := by
  let U := (ℝ ∙ (v - w))ᗮ.reflection
  have hU : U v = w := Submodule.reflection_sub hvw
  have hUs : U.symm = U := Submodule.reflection_symm
  let f := U.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ E)
  have hf (T : X →L[ℝ] E) (x : X) : f T x = T (U x) := by
    rw [show f T x = T (U.symm x) from rfl, hUs]
  have hff : Function.Involutive f := fun T => by
    ext x
    rw [hf, hf, show U (U x) = x from congrArg (fun V : X ≃ₗᵢ[ℝ] X => V (U x)) hUs.symm
      |>.trans (U.symm_apply_apply x)]
  have himage : f '' shortContractions K t w = shortContractions K t v := by
    have hmem (T : X →L[ℝ] E) :
        f T ∈ shortContractions K t v ↔ T ∈ shortContractions K t w := by
      change ((∀ x : X, ‖x‖ = 1 → gauge (K : Set E) (f T x) ≤ 1) ∧
        gauge (K : Set E) (f T v) ≤ t) ↔
        ((∀ x : X, ‖x‖ = 1 → gauge (K : Set E) (T x) ≤ 1) ∧
          gauge (K : Set E) (T w) ≤ t)
      simp only [hf, hU]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro h x hx
        have h' := h (U.symm x) (by simpa using hx)
        simpa using h'
      · intro h x hx
        exact h (U x) (by simpa using hx)
    exact Set.Subset.antisymm
      (by rintro _ ⟨T, hT, rfl⟩; exact (hmem T).mpr hT)
      (fun T hT => ⟨f T, (hmem (f T)).mp (by rwa [hff T]), hff T⟩)
  have hdet : |LinearMap.det f.toLinearMap| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow, pow_two, ← LinearMap.det_comp]
    have heq : f.toLinearMap.comp f.toLinearMap = LinearMap.id := LinearMap.ext hff
    rw [heq, LinearMap.det_id]
  rw [← himage, μ.addHaar_image_continuousLinearEquiv, hdet, ENNReal.ofReal_one, one_mul]

omit [InnerProductSpace ℝ X] in
private lemma exists_near_mem_finset {C : Finset X} {δ : ℝ≥0}
    (hcover : Metric.IsCover δ (sphere (0 : X) 1) C) {x : X} (hx : ‖x‖ = 1) :
    ∃ y ∈ C, dist x y ≤ (δ : ℝ) := by
  obtain ⟨y, hy, hxy⟩ := hcover (mem_sphere_zero_iff_norm.mpr hx)
  change edist x y ≤ (δ : ℝ≥0∞) at hxy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg] at hxy
  exact ⟨y, hy, hxy⟩

private lemma finset_nonempty_of_isCover_sphere_zero [Nontrivial X]
    {C : Finset X} {δ : ℝ≥0} (hcover : Metric.IsCover δ (sphere (0 : X) 1) C) :
    C.Nonempty := by
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : X)).mpr zero_le_one
  obtain ⟨v, hv, -⟩ := exists_near_mem_finset hcover (mem_sphere_zero_iff_norm.mp hx)
  exact ⟨v, hv⟩

private lemma sum_shortContractions_subset_smul {K : ConvexBody E} (h0 : (K : Set E) ∈ 𝓝 (0 : E))
    {τ : ℝ} (hτ₁ : τ ≤ 1)
    {C : Finset X} (hC : C.Nonempty) (hSphere : (C : Set X) ⊆ sphere (0 : X) 1)
    {δ : ℝ≥0} (hcover : Metric.IsCover δ (sphere (0 : X) 1) C)
    (hδ : (δ : ℝ) ^ 2 ≤ τ / 2) :
    (∑ v ∈ C, shortContractions K (1 - 7 * τ / 8) v) ⊆
      ((C.card : ℝ) - 3 * τ / 16) • contractionOperators X K := by
  classical
  let r := (C.card : ℝ) - 3 * τ / 16
  have hN : (1 : ℝ) ≤ C.card := by exact_mod_cast hC.card_pos
  have hr : 0 < r := by dsimp only [r]; linarith
  intro T hT
  refine ⟨r⁻¹ • T, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, hdist⟩ := exists_near_mem_finset hcover hx
    have hv' := mem_sphere_zero_iff_norm.mp (hSphere hv)
    have hdist_sq := (pow_le_pow_left₀ dist_nonneg hdist 2).trans hδ
    let b (u : X) := 1 - if u = v then 3 * τ / 16 else 0
    have hb (u : X) (_hu : u ∈ C) (P : X →L[ℝ] E)
        (hP : P ∈ shortContractions K (1 - 7 * τ / 8) u) : gauge (K : Set E) (P x) ≤ b u := by
      by_cases huv : u = v
      · subst u
        have h := two_mul_gauge_contraction_le h0 hP.1 hx hv'
        simp only [b, ite_true]
        linarith [hP.2]
      · simpa only [b, ite_eq_right huv, sub_zero] using hP.1 x hx
    have hs := gauge_sum_contraction_le K h0 C x hb hT
    have hsum : ∑ u ∈ C, b u = r := by
      dsimp only [b, r]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' _ _ _]
      simp [hv]
    rw [hsum] at hs
    rw [smul_apply, gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul]
    exact (inv_mul_le_one₀ hr).mpr hs
  · change r • (r⁻¹ • T) = T
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

variable [FiniteDimensional ℝ X]

private lemma finrank_contractionOperatorSpace :
    Module.finrank ℝ (X →L[ℝ] E) = Module.finrank ℝ X * Module.finrank ℝ E :=
  ((LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] E) ≃ₗ[ℝ] (X →L[ℝ] E)).finrank_eq.symm).trans
    (Module.finrank_linearMap ℝ ℝ X E)

variable [FiniteDimensional ℝ E] [Nontrivial X] [Nontrivial E]
  [MeasurableSpace (X →L[ℝ] E)] [BorelSpace (X →L[ℝ] E)]

/-- Relative Haar volume of the contractions that fail the lower gauge bound.
The net `C` controls the Brunn–Minkowski average and `S` detects failures of the gauge bound. -/
theorem measure_contractionOperators_bad_le_of_cover (μ : Measure (X →L[ℝ] E)) [μ.IsAddHaarMeasure]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {ε : ℝ} (hε : 0 < ε) {C S : Finset X}
    (hSphere : (C : Set X) ⊆ sphere (0 : X) 1)
    (hSphereS : (S : Set X) ⊆ sphere (0 : X) 1)
    {δ ρ : ℝ≥0} (hcover : Metric.IsCover δ (sphere (0 : X) 1) C)
    (hcoverS : Metric.IsCover ρ (sphere (0 : X) 1) S)
    (hδ : (δ : ℝ) ^ 2 ≤ (ε / (1 + ε)) / 2) (hρ : (ρ : ℝ) ≤ (ε / (1 + ε)) / 8) :
    μ {T ∈ contractionOperators X K |
      ∃ x : X, ‖x‖ = 1 ∧ gauge (K : Set E) (T x) < (1 + ε)⁻¹} ≤
      ENNReal.ofReal ((S.card : ℝ) *
        Real.exp (-(3 * (ε / (1 + ε)) * Module.finrank ℝ X * Module.finrank ℝ E /
          (16 * C.card)))) *
          μ (contractionOperators X K) := by
  classical
  let N := C.card
  let D := Module.finrank ℝ (X →L[ℝ] E)
  let A := contractionOperators X K
  let τ := ε / (1 + ε)
  have h1 : 0 < 1 + ε := by linarith
  have hτ₁ : τ ≤ 1 := (div_le_one h1).mpr (by linarith)
  let B (v : X) := shortContractions K (1 - 7 * τ / 8) v
  have hnhds := mem_interior_iff_mem_nhds.mp h0
  have hD : 0 < D := by
    dsimp only [D]
    rw [finrank_contractionOperatorSpace]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (X →L[ℝ] E) := Module.nontrivial_of_finrank_pos (R := ℝ) hD
  have hC := finset_nonempty_of_isCover_sphere_zero hcover
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hC.card_pos
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN
  let q := 1 - 3 * τ / (16 * (N : ℝ))
  have hq : 0 ≤ q := by
    dsimp only [q]
    apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
    linarith
  have hqN : (N : ℝ) * q = N - 3 * τ / 16 := by
    dsimp only [q]
    field_simp [hN₀.ne']
  have hr : (0 : ℝ) ≤ N - 3 * τ / 16 := by linarith
  have hsub := sum_shortContractions_subset_smul hnhds hτ₁ hC hSphere hcover hδ
  have hvol (v : X) (hv : v ∈ sphere (0 : X) 1) : μ (B v) ≤
      ENNReal.ofReal (Real.exp (-(3 * τ * (D : ℝ) / (16 * N)))) * μ A := by
    have hBM := brunn_minkowski_sum_compact μ C B
      (fun i _ => isCompact_shortContractions hnhds _ i)
      (fun i _ => shortContractions_nonempty (by linarith : 0 ≤ 1 - 7 * τ / 8) i)
    simp only [one_div] at hBM
    have hsum : (∑ i ∈ C, μ (B i) ^ ((D : ℝ)⁻¹)) = N * μ (B v) ^ ((D : ℝ)⁻¹) := by
      calc
        _ = ∑ _i ∈ C, μ (B v) ^ ((D : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [show μ (B i) = μ (B v) from
            measure_shortContractions_eq μ K _
              ((mem_sphere_zero_iff_norm.mp (hSphere hi)).trans
                (mem_sphere_zero_iff_norm.mp hv).symm)]
        _ = _ := by simp [N, nsmul_eq_mul]
    rw [← show D = Module.finrank ℝ (X →L[ℝ] E) from rfl, hsum] at hBM
    have hshrink := ENNReal.rpow_le_rpow (measure_mono (μ := μ) hsub)
      (show 0 ≤ ((D : ℝ)⁻¹) by positivity)
    rw [μ.addHaar_smul_of_nonneg hr, ENNReal.ofReal_pow hr,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ ((D : ℝ)⁻¹)),
      ENNReal.pow_rpow_inv_natCast hD.ne', ← hqN, ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast] at hshrink
    have hroot := hBM.trans hshrink
    rw [mul_assoc, ENNReal.mul_le_mul_iff_right (by exact_mod_cast hC.card_pos.ne') (by simp)]
      at hroot
    have hpow := pow_le_pow_left₀ zero_le hroot D
    rw [mul_pow, ENNReal.rpow_inv_natCast_pow hD.ne', ENNReal.rpow_inv_natCast_pow hD.ne',
      ← ENNReal.ofReal_pow hq] at hpow
    refine hpow.trans ?_
    gcongr
    have he := Real.add_one_le_exp (-(3 * τ / (16 * (N : ℝ))))
    calc
      q ^ D ≤ (Real.exp (-(3 * τ / (16 * (N : ℝ))))) ^ D :=
        pow_le_pow_left₀ hq (by dsimp only [q]; linarith) _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hcoverBad : {T ∈ A | ∃ x : X, ‖x‖ = 1 ∧ gauge (K : Set E) (T x) < (1 + ε)⁻¹} ⊆
      ⋃ v ∈ S, B v := by
    rintro T ⟨hT, x, hx, hlt⟩
    obtain ⟨v, hv, hdist⟩ := exists_near_mem_finset hcoverS hx
    refine mem_iUnion₂.mpr ⟨v, hv, hT, ?_⟩
    have h := gauge_add_le K.convex (absorbent_nhds_zero hnhds) (T x) (T (v - x))
    rw [← map_add, show x + (v - x) = v by abel] at h
    have hvx := contractionOperators_apply_le hT (v - x)
    rw [← dist_eq_norm, dist_comm v x] at hvx
    have heq : (1 + ε)⁻¹ = 1 - τ := by
      dsimp only [τ]
      field_simp [h1.ne']
      ring
    rw [heq] at hlt
    linarith [hdist.trans hρ]
  have hmass := (measure_mono (μ := μ) hcoverBad).trans (measure_biUnion_finset_le S B)
  refine hmass.trans ((Finset.sum_le_sum fun v hv => hvol v (hSphereS hv)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast S.card,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
  simp only [D, finrank_contractionOperatorSpace, Nat.cast_mul, N, τ, A, mul_assoc]

end EuclideanDomain

private lemma dimension_le_two_mul_pow {k : ℕ} (hk : 0 < k) :
    (k : ℝ) + 1 / 2 ≤ 2 * (4 / 3 : ℝ) ^ (k - 1) := by
  have hpow (n : ℕ) :
      1 + (n : ℝ) / 3 + (n : ℝ) * ((n : ℝ) - 1) / 18 ≤ (4 / 3 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · norm_num
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [hn, mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 4 / 3 by norm_num)]
  have h := hpow (k - 1)
  rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one] at h
  nlinarith only [h, sq_nonneg ((k : ℝ) - 3)]

private lemma contraction_volume_factor_le_half {ε d : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    {k : ℕ} (hk : 0 < k) {N J : ℝ} (hN₀ : 0 < N)
    (hN : N ≤ 2 * (k : ℝ) * (18 / ε) ^ (((k : ℝ) - 1) / 2))
    (hJ : J ≤ (25 / ε) ^ k)
    (hd : (32 / ε) ^ (((k : ℝ) + 1) / 2) * Real.log (32 / ε) ≤ d) :
    J * Real.exp (-(ε * k * d / (8 * N))) ≤ 1 / 2 := by
  let A := (18 : ℝ) / ε
  let B := (32 : ℝ) / ε
  let p := ((k : ℝ) - 1) / 2
  let P := (25 / ε : ℝ) ^ k
  have hB : 4 ≤ B := (le_div_iff₀ hε).mpr (by linarith)
  have hB₀ : 0 < B := by linarith
  have hA₀ : 0 < A := by dsimp only [A]; positivity
  have hP₀ : 0 < P := by dsimp only [P]; positivity
  have hlog₀ : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hd₀ : 0 ≤ d := (mul_nonneg (Real.rpow_nonneg hB₀.le _) hlog₀).trans hd
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogP : Real.log (2 * P) ≤ ((k : ℝ) + 1 / 2) * Real.log B := by
    have hlog2 : Real.log 2 ≤ Real.log B / 2 := by
      have h := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hB
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
      norm_num at h
      linarith
    have hlog25 : Real.log (25 / ε) ≤ Real.log B :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le)
    rw [Real.log_mul two_ne_zero hP₀.ne']
    dsimp only [P]
    rw [Real.log_pow]
    nlinarith only [hlog2, mul_le_mul_of_nonneg_left hlog25 hk₀.le]
  have hratio : B ^ p = (4 / 3 : ℝ) ^ (k - 1) * A ^ p := by
    have hq : Real.sqrt (16 / 9) = 4 / 3 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one]
    rw [show B = (16 / 9) * A by dsimp only [A, B]; ring,
      Real.mul_rpow (by norm_num) hA₀.le]
    congr 1
    dsimp only [p]
    rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), hq, ← hk_cast, Real.rpow_natCast]
  have hscale : 16 * A ^ p * (2 * (4 / 3 : ℝ) ^ (k - 1)) = ε * B ^ (p + 1) := by
    have hεB : ε * B = 32 := by dsimp only [B]; field_simp
    rw [Real.rpow_add hB₀, Real.rpow_one, show ε * (B ^ p * B) = (ε * B) * B ^ p by ring,
      hεB, hratio]
    ring
  have hdim : B ^ (p + 1) * Real.log B ≤ d := by
    have hp : p + 1 = ((k : ℝ) + 1) / 2 := by dsimp only [p]; ring
    rwa [hp]
  have ha : Real.log (2 * P) ≤ ε * d / (16 * A ^ p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (((k : ℝ) + 1 / 2) * Real.log B) * (16 * A ^ p) :=
        mul_le_mul_of_nonneg_right hlogP (by positivity)
      _ ≤ (2 * (4 / 3 : ℝ) ^ (k - 1) * Real.log B) * (16 * A ^ p) := by
        gcongr
        exact dimension_le_two_mul_pow hk
      _ = (16 * A ^ p * (2 * (4 / 3 : ℝ) ^ (k - 1))) * Real.log B := by ring
      _ = ε * (B ^ (p + 1) * Real.log B) := by rw [hscale, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdim hε.le
  have hdecay : ε * d / (16 * A ^ p) ≤ ε * (k : ℝ) * d / (8 * N) := by
    calc
      _ = ε * (k : ℝ) * d / (8 * (2 * (k : ℝ) * A ^ p)) := by
        field_simp [hk₀.ne', (Real.rpow_pos_of_pos hA₀ p).ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hN (by norm_num))
  calc
    _ ≤ P * Real.exp (-(ε * (k : ℝ) * d / (8 * N))) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ ≤ P * Real.exp (-(ε * d / (16 * A ^ p))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdecay)) hP₀.le
    _ ≤ 1 / 2 := by
      apply (le_div_iff₀ zero_lt_two).mpr
      calc
        _ = Real.exp (Real.log (2 * P) - ε * d / (16 * A ^ p)) := by
          rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, div_eq_mul_inv]
          ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ha)

/-- Under the polynomial dimension bound, the operators that take some unit vector below
gauge `(1 + ε)⁻¹` occupy at most half the volume of the contraction operators. -/
theorem measure_contractionOperators_bad_le_half {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace (X →L[ℝ] E)] [BorelSpace (X →L[ℝ] E)]
    (μ : Measure (X →L[ℝ] E)) [μ.IsAddHaarMeasure] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hd : (32 / ε) ^ (((Module.finrank ℝ X : ℝ) + 1) / 2) * Real.log (32 / ε) ≤
      (Module.finrank ℝ E : ℝ)) :
    μ {T ∈ contractionOperators X K |
      ∃ x : X, ‖x‖ = 1 ∧ gauge (K : Set E) (T x) < (1 + ε)⁻¹} ≤
      ENNReal.ofReal (1 / 2) * μ (contractionOperators X K) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let k := Module.finrank ℝ X
  have hk : 0 < k := Module.finrank_pos
  let τ := ε / (1 + ε)
  have h1 : 0 < 1 + ε := by linarith
  have hτ : 0 < τ := div_pos hε h1
  have hτ_lower : 2 * ε / 3 ≤ τ := by
    apply (le_div_iff₀ h1).mpr
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₂)]
  have hτ_upper : τ ≤ 1 / 3 := (div_le_iff₀ h1).mpr (by linarith)
  let δ : ℝ≥0 := ⟨Real.sqrt (τ / 2), Real.sqrt_nonneg _⟩
  let ρ : ℝ≥0 := ⟨τ / 8, by positivity⟩
  have hδ₀ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : (δ : ℝ) ^ 2 = τ / 2 := Real.sq_sqrt (by positivity)
  have hδ_upper : (δ : ℝ) ≤ 5 / 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hδ_sq]
    linarith
  have hδ₁ : δ ≤ 1 := by exact_mod_cast (hδ_upper.trans (by norm_num : (5 / 12 : ℝ) ≤ 1))
  have hρ₀ : 0 < ρ := by change 0 < τ / 8; positivity
  have hρ_lower : ε / 12 ≤ (ρ : ℝ) := by
    change ε / 12 ≤ τ / 8
    linarith
  obtain ⟨C, hC, hcover, hcard⟩ := exists_finset_isCover_sphere_zero (volume : Measure X) hδ₀ hδ₁
  obtain ⟨S, hS, hcoverS, hcardS⟩ := exists_finset_isCover_of_subset_closedBall (volume : Measure X)
    (sphere_subset_closedBall : sphere (0 : X) 1 ⊆ closedBall (0 : X) 1) hρ₀
  have hbase : 2 / (δ : ℝ) + 1 ≤ Real.sqrt (18 / ε) := by
    have hδ_pos : (0 : ℝ) < δ := hδ₀
    apply (mul_le_mul_iff_left₀ hδ_pos).mp
    rw [show (2 / (δ : ℝ) + 1) * (δ : ℝ) = 2 + (δ : ℝ) by field_simp [hδ_pos.ne']]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hδ_sq]
    calc
      _ ≤ (2 + 5 / 12 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 6 := by norm_num
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        linarith
  have hCard : (C.card : ℝ) ≤ 2 * (k : ℝ) * (18 / ε) ^ (((k : ℝ) - 1) / 2) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one]
    rw [Real.rpow_div_two_eq_sqrt _ (by positivity), ← hk_cast, Real.rpow_natCast]
    exact hcard.trans (by gcongr)
  have hbaseS : 2 / (ρ : ℝ) + 1 ≤ 25 / ε := by
    have hρ_pos : (0 : ℝ) < ρ := hρ₀
    have h := (div_le_div_iff₀ hρ_pos hε).mpr (show (2 : ℝ) * ε ≤ 24 * ρ by linarith)
    have hε₁ : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith [show (25 : ℝ) / ε = 24 / ε + 1 / ε by ring]
  have hCardS : (S.card : ℝ) ≤ (25 / ε) ^ k :=
    hcardS.trans (pow_le_pow_left₀ (by positivity) hbaseS _)
  have hCne := finset_nonempty_of_isCover_sphere_zero hcover
  have hC₀ : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
  have h := measure_contractionOperators_bad_le_of_cover μ K h0 hε hC hS hcover hcoverS
    hδ_sq.le le_rfl
  refine h.trans ?_
  gcongr
  calc
    _ ≤ (S.card : ℝ) * Real.exp (-(ε * (k : ℝ) * Module.finrank ℝ E / (8 * C.card))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
      change ε * (k : ℝ) * Module.finrank ℝ E / (8 * C.card) ≤
        3 * τ * k * Module.finrank ℝ E / (16 * C.card)
      rw [show ε * (k : ℝ) * Module.finrank ℝ E / (8 * C.card) =
        2 * ε * k * Module.finrank ℝ E / (16 * C.card) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 2 * ε ≤ 3 * τ)
          (Nat.cast_nonneg k)) (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := contraction_volume_factor_le_half hε hε₂ hk hC₀ hCard hCardS hd

/-- **Polynomial Dvoretzky theorem (Klartag–Moshe).** For `0 < ε ≤ 1 / 2` and `k ≥ 1`, the
condition `(32 / ε)^((k + 1) / 2) * log (32 / ε) ≤ d` ensures that a `d`-dimensional
convex body containing the origin in its interior admits a central section of dimension `k`
within distortion `1 + ε` of a centered ellipsoid. -/
theorem dvoretzky_theorem_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hd : (32 / ε) ^ (((k : ℝ) + 1) / 2) * Real.log (32 / ε) ≤ (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ / (1 + ε) ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ ‖w‖) ∧
      let S := (F.subtype.comp T.toLinearMap) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      S ⊆ (K : Set E) ∩ (F : Set E) ∧ (K : Set E) ∩ (F : Set E) ⊆ (1 + ε) • S := by
  let X := EuclideanSpace ℝ (Fin k)
  have hkX : Module.finrank ℝ X = k := finrank_euclideanSpace_fin
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hkX])
  have hd₀ : 0 < Module.finrank ℝ E := by
    have hpos : (1 : ℝ) < 32 / ε := (lt_div_iff₀ hε).mpr (by linarith)
    have h := (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hpos) _)
      (Real.log_pos hpos)).trans_le hd
    exact_mod_cast h
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd₀
  let _ : MeasurableSpace (X →L[ℝ] E) := borel _
  have : BorelSpace (X →L[ℝ] E) := ⟨rfl⟩
  let μ : Measure (X →L[ℝ] E) := Measure.addHaar
  let A := contractionOperators X K
  let Bad := {T ∈ A | ∃ x : X, ‖x‖ = 1 ∧ gauge (K : Set E) (T x) < (1 + ε)⁻¹}
  have hvol : μ Bad ≤ ENNReal.ofReal (1 / 2) * μ A :=
    measure_contractionOperators_bad_le_half μ K h0 hε hε₂ (by simpa only [hkX] using hd)
  have hnhds := mem_interior_iff_mem_nhds.mp h0
  have hA₀ : 0 < μ A := measure_contractionOperators_pos μ K hnhds
  have hA_lt : μ A ≠ ⊤ := (isCompact_contractionOperators K hnhds).measure_lt_top.ne
  have hm : μ Bad < μ A := hvol.trans_lt
    (calc
      _ < 1 * μ A := (ENNReal.mul_lt_mul_iff_left hA₀.ne' hA_lt).mpr
        (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num)
      _ = _ := one_mul _)
  obtain ⟨L, hL, hgood⟩ : ∃ L ∈ A, L ∉ Bad := by
    by_contra! h
    exact hm.not_ge (measure_mono h)
  have hε₁ : 0 < 1 + ε := by linarith
  have hlower (w : X) : ‖w‖ / (1 + ε) ≤ gauge (K : Set E) (L w) := by
    by_cases hw : w = 0
    · simp [hw]
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnorm : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have h := not_lt.mp (fun hlt => hgood ⟨hL, ‖w‖⁻¹ • w, hnorm, hlt⟩)
    rw [map_smul, gauge_smul_of_nonneg (inv_nonneg.mpr hn.le), smul_eq_mul] at h
    rw [div_eq_mul_inv]
    exact (le_inv_mul_iff₀ hn).mp h
  have hL_inj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [injective_iff_map_eq_zero]
    intro w hw
    change L w = 0 at hw
    have h := hlower w
    rw [hw, gauge_zero, div_le_iff₀ hε₁, zero_mul] at h
    exact norm_le_zero_iff.mp h
  let F := L.toLinearMap.range
  let T : X ≃ₗ[ℝ] F := LinearEquiv.ofInjective L.toLinearMap hL_inj
  refine ⟨F, T, T.finrank_eq.symm.trans hkX,
    fun w => ⟨hlower w, contractionOperators_apply_le hL w⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, (T w).property⟩
    rw [← K.isClosed.closure_eq]
    exact (gauge_le_one_iff_mem_closure K.convex hnhds).mp
      ((contractionOperators_apply_le hL w).trans (mem_closedBall_zero_iff.mp hw))
  · rintro y ⟨hyK, hyF⟩
    let w : X := T.symm ⟨y, hyF⟩
    have hy : L w = y := congrArg Subtype.val (T.apply_symm_apply ⟨y, hyF⟩)
    have hw : ‖w‖ ≤ 1 + ε := by
      have h := (hlower w).trans (hy ▸ gauge_le_one_of_mem hyK)
      exact (div_le_one hε₁).mp h
    refine ⟨L ((1 + ε)⁻¹ • w), ⟨(1 + ε)⁻¹ • w, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε₁.le)]
      exact (inv_mul_le_one₀ hε₁).mpr hw
    · change (1 + ε) • L ((1 + ε)⁻¹ • w) = y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hε₁.ne', one_smul, hy]

end

end ConvexGeom
