/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.JohnEllipsoid
public import ConvexGeom.Affine.MeyerPajor
public import ConvexGeom.Metric.Blaschke

import Mathlib.Analysis.Convex.Measure

/-!
# The Blaschke–Santaló Inequality and Urysohn's Inequality

This module combines the Meyer–Pajor Steiner symmetrization inequality with Blaschke's selection
theorem and the strict decrease of the second moment to prove the general and origin-symmetric
**Blaschke–Santaló inequalities**, and deduces **Urysohn's inequality** via dual Urysohn.

## Main statements

* `ConvexGeom.blaschke_santalo`, `ConvexGeom.blaschke_santalo_symmetric`: general and
  origin-symmetric Blaschke–Santaló inequalities `𝒫*(K) ≤ vol(B₁)²`.
* `ConvexGeom.urysohn_inequality`: Urysohn's volume–mean-width inequality
  `(vol(K) / vol(B₁))^(1 / d) ≤ meanWidth K`.

## References

* [M. Meyer and A. Pajor, *On the Blaschke–Santaló inequality*][meyerpajor1990].
* [K. Ball, *An Elementary Introduction to Modern Convex Geometry*][ball1997], Lectures 2 & 5.
* [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*][schneider2014].
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015].
-/

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal NNReal

namespace ConvexGeom

public section

/-! ### 1. The Blaschke–Santaló Inequality -/

section BlaschkeSantalo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- 1D case of the Blaschke–Santaló inequality: every 1D compact convex body with nonempty
interior is a closed ball, attaining equality. -/
private lemma blaschke_santalo_finrank_one (K : ConvexBody E)
    (hne : (interior (K : Set E)).Nonempty) (hd1 : Module.finrank ℝ E = 1) :
    santaloMahlerVolume (volume : Measure E) (K : Set E) ≤
      volume (closedBall (0 : E) 1) ^ 2 := by
  let b : OrthonormalBasis (Fin 1) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hd1)
  let e : E ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x => (b.repr x).ofLp 0
      invFun := fun t => t • b 0
      left_inv := fun x => by
        have h := b.sum_repr' x
        simp only [Fin.sum_univ_one] at h
        simpa [OrthonormalBasis.repr_apply_apply] using h
      right_inv := fun t => by
        simp [map_smul, b.repr_self]
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      norm_map' := fun x => by
        have h := b.repr.norm_map x
        rw [EuclideanSpace.norm_eq] at h
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at h
        simpa [Real.norm_eq_abs] using h }
  let I : Set ℝ := e '' (K : Set E)
  have hIc : IsCompact I := K.isCompact.image e.continuous
  have hIconv : Convex ℝ I := K.convex.linear_image e.toLinearMap
  have hIne : I.Nonempty := K.nonempty.image e
  set a := sInf I
  set c := sSup I
  have hI_eq : I = Icc a c := by
    apply Subset.antisymm
    · exact fun t ht => ⟨csInf_le hIc.bddBelow ht, le_csSup hIc.bddAbove ht⟩
    · exact hIconv.ordConnected.out (hIc.sInf_mem hIne) (hIc.sSup_mem hIne)
  have hI_int_ne : (interior I).Nonempty := by
    rw [show I = e.toHomeomorph '' (K : Set E) from rfl, ← e.toHomeomorph.image_interior]
    exact hne.image _
  have hac : a < c := by
    rw [hI_eq, interior_Icc] at hI_int_ne
    obtain ⟨t, ht1, ht2⟩ := hI_int_ne
    linarith
  set mid : ℝ := (a + c) / 2
  set rad : ℝ := (c - a) / 2
  have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
  set z : E := e.symm mid
  have hz_int : z ∈ interior (K : Set E) := by
    have hmid_int : mid ∈ interior I := by
      rw [hI_eq, interior_Icc]; dsimp only [mid]; constructor <;> linarith
    rw [show I = e.toHomeomorph '' (K : Set E) from rfl,
      ← e.toHomeomorph.image_interior] at hmid_int
    rcases hmid_int with ⟨x, hx, hxe⟩
    have hxz : x = z := by
      dsimp only [z]
      rw [← hxe]
      exact (e.symm_apply_apply x).symm
    rwa [← hxz]
  have hshift : (fun x : E => x - z) '' (K : Set E) = closedBall (0 : E) rad := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, ← e.norm_map, map_sub, e.apply_symm_apply, Real.norm_eq_abs,
        abs_le]
      have hxI : e x ∈ Icc a c := hI_eq ▸ ⟨x, hx, rfl⟩
      dsimp only [mid, rad]; constructor <;> linarith [hxI.1, hxI.2]
    · intro hy
      rw [mem_closedBall_zero_iff, ← e.norm_map, Real.norm_eq_abs, abs_le] at hy
      have hmemI : e y + mid ∈ I := by
        rw [hI_eq]; dsimp only [mid, rad] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
      rcases hmemI with ⟨x, hxK, hxe⟩
      refine ⟨x, hxK, e.injective ?_⟩
      rw [map_sub, e.apply_symm_apply, hxe, add_sub_cancel_right]
  have hAt : mahlerVolumeAt (volume : Measure E) (K : Set E) z =
      volume (closedBall (0 : E) 1) ^ 2 := by
    rw [mahlerVolumeAt, hshift]
    have hsmul : closedBall (0 : E) rad = rad • closedBall (0 : E) 1 := by
      ext y; simp only [mem_closedBall_zero_iff, mem_smul_set]
      constructor
      · intro hy
        refine ⟨rad⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hrad_pos.ne', one_smul]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrad_pos),
          inv_mul_le_iff₀ hrad_pos, mul_one]
        exact hy
      · rintro ⟨w, hw, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos]; nlinarith
    rw [hsmul, mahlerVolume_smul volume hrad_pos.ne', mahlerVolume, polarBody_closedBall one_pos,
      inv_one, sq]
  exact (santaloMahlerVolume_le_mahlerVolumeAt volume hz_int).trans_eq hAt

omit [MeasurableSpace E] [BorelSpace E] in
/-- The John-position sandwich family `{L | B₁ ⊆ L ⊆ d·B₁}` is compact in the Hausdorff metric. -/
private lemma isCompact_johnPositionFamily (d : ℕ) :
    IsCompact {L : ConvexBody E | closedBall (0 : E) 1 ⊆ (L : Set E) ∧
      (L : Set E) ⊆ closedBall (0 : E) (d : ℝ)} := by
  have hsub_closed : IsClosed {L : ConvexBody E | closedBall (0 : E) 1 ⊆ (L : Set E)} := by
    have heq : {L : ConvexBody E | closedBall (0 : E) 1 ⊆ (L : Set E)} =
        ⋂ u : sphere (0 : E) 1, {L : ConvexBody E | 1 ≤ supportFn L u.val} := by
      ext L
      simp only [mem_ofPred_eq, mem_iInter]
      rw [← coe_bodyClosedBall (0 : E) zero_le_one, ← supportFn_le_iff_subset]
      constructor
      · intro h u
        have := h u.val
        rwa [supportFn_bodyClosedBall, inner_zero_left, zero_add, one_mul,
          mem_sphere_zero_iff_norm.mp u.property] at this
      · intro h v
        rw [supportFn_bodyClosedBall, inner_zero_left, zero_add, one_mul]
        by_cases hv : v = 0
        · subst hv; simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
          have h1 := h u
          have hv_eq : v = ‖v‖ • u.val := by
            dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
          rw [hv_eq, supportFn_smul L hv_pos.le, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos,
            mem_sphere_zero_iff_norm.mp u.property, mul_one]
          nlinarith
    rw [heq]
    refine isClosed_iInter fun u => isClosed_le continuous_const ?_
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun L₁ L₂ => ?_).continuous
    have hmem : u.val ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp u.property]
    have h1 := BoundedContinuousFunction.dist_coe_le_dist
      (f := supportFnOnBall L₁) (g := supportFnOnBall L₂) ⟨u.val, hmem⟩
    rw [← dist_eq_dist_supportFnOnBall] at h1
    simpa [supportFnOnBall_apply] using h1
  exact (isCompact_subset_closedBall (E := E) (d : ℝ)).of_isClosed_subset
    (hsub_closed.inter (isCompact_subset_closedBall (E := E) (d : ℝ)).isClosed)
    (fun _ h => h.2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A convex body containing `B₁` that is invariant under reflection across every hyperplane
through the origin is a centered Euclidean ball `bodyClosedBall 0 R` with `R > 0`. -/
private lemma eq_bodyClosedBall_of_reflectBody_eq [Nontrivial E] (K₀ : ConvexBody E)
    (hB1 : closedBall (0 : E) 1 ⊆ (K₀ : Set E))
    (hrefl : ∀ {u : E} (hu : ‖u‖ = 1), reflectBody hu K₀ = K₀) :
    ∃ (R : ℝ) (hR : 0 < R), K₀ = bodyClosedBall (0 : E) hR.le := by
  obtain ⟨u₀, hu₀⟩ : ∃ u : E, ‖u‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  set R : ℝ := supportFn K₀ u₀
  have hR_ge1 : 1 ≤ R := by
    have h1 := supportFn_mono (K := bodyClosedBall (0 : E) zero_le_one) (L := K₀)
      (by rw [coe_bodyClosedBall]; exact hB1) u₀
    rwa [supportFn_bodyClosedBall, inner_zero_left, zero_add, one_mul, hu₀] at h1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  refine ⟨R, hR_pos, ?_⟩
  apply supportFn_injective
  ext v
  rw [supportFn_bodyClosedBall, inner_zero_left, zero_add]
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have hsup_w : supportFn K₀ w = R := by
      by_cases hwu : w = u₀
      · rw [hwu]
      · have hne_wu : w - u₀ ≠ 0 := sub_ne_zero.mpr hwu
        have hnorm_pos : 0 < ‖w - u₀‖ := norm_pos_iff.mpr hne_wu
        set z : E := ‖w - u₀‖⁻¹ • (w - u₀)
        have hz : ‖z‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hrefl_w : reflectHyperplane hz w = u₀ := by
          rw [reflectHyperplane_apply]
          have hinner : 2 * ⟪w, w - u₀⟫ = ‖w - u₀‖ ^ 2 := by
            rw [norm_sub_sq_real, hw, hu₀, inner_sub_right, real_inner_self_eq_norm_sq, hw]; ring
          have hcoeff : 2 * ⟪w, z⟫ = ‖w - u₀‖ := by
            dsimp only [z]
            rw [inner_smul_right, ← mul_assoc, mul_comm 2 ‖w - u₀‖⁻¹, mul_assoc, hinner]
            field_simp [hnorm_pos.ne']
          rw [hcoeff]; dsimp only [z]
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul, sub_sub_cancel]
        calc
          supportFn K₀ w = supportFn (reflectBody hz K₀) w := by rw [hrefl hz]
          _ = supportFn K₀ (reflectHyperplane hz w) := supportFn_reflectBody hz K₀ w
          _ = R := by rw [hrefl_w]
    have hv_eq : v = ‖v‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [hv_eq, supportFn_smul K₀ hv_pos.le, hsup_w, norm_smul, Real.norm_eq_abs,
      abs_of_pos hv_pos, hw, mul_one, mul_comm]

/-- **The Blaschke–Santaló Inequality (General Convex Bodies):**
for every convex body `K : ConvexBody E` with nonempty interior in any nontrivial
finite-dimensional real inner product space `E`,
$$\mathcal{P}^*(K) = \inf_{z \in \mathrm{int}(K)} \mathrm{vol}(K)\,\mathrm{vol}((K - z)^\circ)
  \le \mathrm{vol}(\overline{B}(0, 1))^2.$$ -/
theorem blaschke_santalo [Nontrivial E] (K : ConvexBody E)
    (hne : (interior (K : Set E)).Nonempty) :
    santaloMahlerVolume (volume : Measure E) (K : Set E) ≤
      volume (closedBall (0 : E) 1) ^ 2 := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  -- Handle `d = 1` directly: every 1D compact convex body with nonempty interior is a closed ball!
  by_cases hd1 : d = 1
  · exact blaschke_santalo_finrank_one K hne hd1
  -- Main case `d ≥ 2`: reduce to John's position inside the compact family `𝒞` and optimize!
  have hd2 : 2 ≤ d := by omega
  let 𝒞 : Set (ConvexBody E) :=
    {L : ConvexBody E | closedBall (0 : E) 1 ⊆ (L : Set E) ∧
      (L : Set E) ⊆ closedBall (0 : E) (d : ℝ)}
  -- 1. Show `𝒞` is nonempty and compact in the Hausdorff metric.
  have hB1_mem : bodyClosedBall (0 : E) zero_le_one ∈ 𝒞 := by
    refine ⟨by rw [coe_bodyClosedBall], ?_⟩
    rw [coe_bodyClosedBall]
    exact closedBall_subset_closedBall (by exact_mod_cast hd_pos)
  have h𝒞_compact : IsCompact 𝒞 := isCompact_johnPositionFamily d
  have h𝒞_int_ne : ∀ L ∈ 𝒞, (interior (L : Set E)).Nonempty := fun L hL =>
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 zero_lt_one) hL.1)⟩
  -- 2. Maximize the upper semicontinuous function `santaloMahlerVolume` on compact `𝒞`.
  have husc : UpperSemicontinuousOn
      (fun L : ConvexBody E => santaloMahlerVolume (volume : Measure E) (L : Set E)) 𝒞 :=
    upperSemicontinuousOn_santaloMahlerVolume.mono h𝒞_int_ne
  obtain ⟨K_max, hK_max_𝒞, hK_max⟩ := husc.exists_isMaxOn ⟨_, hB1_mem⟩ h𝒞_compact
  set S_max : ℝ≥0∞ := santaloMahlerVolume (volume : Measure E) (K_max : Set E)
  -- 3. The maximizer set `ℳ := {L ∈ 𝒞 | santaloMahlerVolume L = S_max}` is nonempty and compact.
  let ℳ : Set (ConvexBody E) :=
    {L ∈ 𝒞 | S_max ≤ santaloMahlerVolume (volume : Measure E) (L : Set E)}
  have hℳ_compact : IsCompact ℳ := by
    -- By upper semicontinuity, `{L ∈ 𝒞 | santaloMahlerVolume L < S_max}` is open in `𝒞`,
    -- so its complement `ℳ` in `𝒞` is closed in `𝒞`, hence compact!
    rw [isCompact_iff_isSeqCompact]
    intro Ln hLn
    obtain ⟨L₀, hL₀𝒞, φ, hφ, htend⟩ := h𝒞_compact.isSeqCompact (fun n => (hLn n).1)
    refine ⟨L₀, ⟨hL₀𝒞, ?_⟩, φ, hφ, htend⟩
    by_contra hlt
    push Not at hlt
    have hev := husc L₀ hL₀𝒞 S_max hlt
    have htend_within : Tendsto (Ln ∘ φ) atTop (𝓝[𝒞] L₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun n => (hLn (φ n)).1)
    have hev_n := htend_within.eventually hev
    obtain ⟨n, hn⟩ := hev_n.exists
    exact not_lt.mpr (hLn (φ n)).2 hn
  -- 4. Minimize `secondMoment` on the nonempty compact set `ℳ` to obtain `K₀`.
  obtain ⟨K₀, hK₀ℳ, hK₀_min⟩ :=
    hℳ_compact.exists_isMinOn ⟨K_max, hK_max_𝒞, le_rfl⟩ continuous_secondMoment.continuousOn
  -- 5. Show `reflectBody hu K₀ = K₀` for EVERY unit vector `u`.
  have hK₀_refl : ∀ {u : E} (hu : ‖u‖ = 1), reflectBody hu K₀ = K₀ := fun {u} hu => by
    by_contra hnsym
    let KS₀ : ConvexBody E := bodySteinerSymmDir hu K₀
    have hKS₀_𝒞 : KS₀ ∈ 𝒞 := by
      refine ⟨?_, ?_⟩
      · have h1 := bodySteinerSymmDir_mono hu (K := bodyClosedBall (0 : E) zero_le_one) (L := K₀)
          (by rw [coe_bodyClosedBall]; exact hK₀ℳ.1.1)
        rwa [bodySteinerSymmDir_bodyClosedBall hu zero_le_one, coe_bodyClosedBall] at h1
      · have h1 :=
          bodySteinerSymmDir_mono hu (K := K₀) (L := bodyClosedBall (0 : E) (Nat.cast_nonneg d))
          (by rw [coe_bodyClosedBall]; exact hK₀ℳ.1.2)
        rwa [bodySteinerSymmDir_bodyClosedBall hu (Nat.cast_nonneg d), coe_bodyClosedBall] at h1
    have hKS₀_ℳ : KS₀ ∈ ℳ :=
      ⟨hKS₀_𝒞,
        hK₀ℳ.2.trans (santaloMahlerVolume_le_bodySteinerSymmDir hu hd2 K₀ (h𝒞_int_ne K₀ hK₀ℳ.1))⟩
    have hsec_le : secondMoment K₀ ≤ secondMoment KS₀ := hK₀_min hKS₀_ℳ
    have hsec_lt : secondMoment KS₀ < secondMoment K₀ :=
      secondMoment_bodySteinerSymmDir_lt hu (h𝒞_int_ne K₀ hK₀ℳ.1) hnsym
    linarith
  -- 6. Reflection invariance across every hyperplane forces `K₀ = bodyClosedBall 0 R`!
  obtain ⟨R, hR_pos, hK₀_eq_ball⟩ := eq_bodyClosedBall_of_reflectBody_eq K₀ hK₀ℳ.1.1 hK₀_refl
  -- 7. Compute `S_max ≤ volume (closedBall 0 1) ^ 2` on `K₀ = bodyClosedBall 0 R`.
  have hS_max_le : S_max ≤ volume (closedBall (0 : E) 1) ^ 2 := by
    have hsmul : (K₀ : Set E) = R • closedBall (0 : E) 1 := by
      rw [hK₀_eq_ball, coe_bodyClosedBall]
      ext y; simp only [mem_closedBall_zero_iff, mem_smul_set]
      constructor
      · intro hy
        refine ⟨R⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
          inv_mul_le_iff₀ hR_pos, mul_one]
        exact hy
      · rintro ⟨w, hw, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith
    have h0K₀ : (0 : E) ∈ interior (K₀ : Set E) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (closedBall_mem_nhds 0 zero_lt_one) hK₀ℳ.1.1)
    calc
      S_max ≤ santaloMahlerVolume (volume : Measure E) (K₀ : Set E) := hK₀ℳ.2
      _ ≤ mahlerVolume (volume : Measure E) (K₀ : Set E) :=
          santaloMahlerVolume_le_mahlerVolume volume h0K₀
      _ = volume (closedBall (0 : E) 1) ^ 2 := by
          rw [hsmul, mahlerVolume_smul volume hR_pos.ne', mahlerVolume,
            polarBody_closedBall one_pos,
            inv_one, sq]
  -- 8. Transform arbitrary `K` to John's position inside `𝒞` via
  -- `exists_affineEquiv_isJohnPosition` .
  obtain ⟨A, hJ⟩ := exists_affineEquiv_isJohnPosition K hne
  have hA_cont : Continuous A := by
    have heq : (A : E → E) = fun x => A.linear x + A 0 := funext fun x => by
      have h := A.map_vadd 0 x
      simpa [vadd_eq_add] using h
    rw [heq]
    exact A.linear.toContinuousLinearEquiv.continuous.add continuous_const
  let KJ : ConvexBody E :=
    { carrier := A '' (K : Set E)
      convex' := K.convex.affine_image A.toAffineMap
      isCompact' := K.isCompact.image hA_cont
      nonempty' := K.nonempty.image A }
  have hKJ_𝒞 : KJ ∈ 𝒞 := by
    refine ⟨hJ.1, ?_⟩
    have hsub := subset_finrank_smul_of_john_position KJ hJ
    refine hsub.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d)]
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    nlinarith
  calc
    santaloMahlerVolume (volume : Measure E) (K : Set E)
      = santaloMahlerVolume (volume : Measure E) (KJ : Set E) :=
          (santaloMahlerVolume_affineEquiv volume A (K : Set E)).symm
    _ ≤ S_max := hK_max hKJ_𝒞
    _ ≤ volume (closedBall (0 : E) 1) ^ 2 := hS_max_le

/-- **The Blaschke–Santaló Inequality (Origin-Symmetric Convex Bodies):**
for every origin-symmetric convex body `K : ConvexBody E` with `0 ∈ interior K`,
$$\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) \le \mathrm{vol}(\overline{B}(0, 1))^2.$$ -/
theorem blaschke_santalo_symmetric [Nontrivial E] (K : ConvexBody E)
    (hsym : IsOriginSymmetric (K : Set E)) (h0 : (0 : E) ∈ interior (K : Set E)) :
    mahlerVolume (volume : Measure E) (K : Set E) ≤
      volume (closedBall (0 : E) 1) ^ 2 := by
  rw [mahlerVolume_eq_santaloMahlerVolume_of_isOriginSymmetric K hsym h0]
  exact blaschke_santalo K ⟨0, h0⟩

/-- Real-valued **Blaschke–Santaló Inequality** at a Santaló point `z ∈ interior K`. -/
theorem blaschke_santalo_real [Nontrivial E] (K : ConvexBody E)
    (hne : (interior (K : Set E)).Nonempty) :
    ∃ z ∈ interior (K : Set E),
      volume.real (K : Set E) * volume.real (polarBody ((fun x : E => x - z) '' (K : Set E))) ≤
        volume.real (closedBall (0 : E) 1) ^ 2 := by
  obtain ⟨z, hz, hmin⟩ := exists_santaloPoint K hne
  refine ⟨z, hz, ?_⟩
  have hle : mahlerVolumeAt (volume : Measure E) (K : Set E) z ≤
      volume (closedBall (0 : E) 1) ^ 2 := hmin.trans_le (blaschke_santalo K hne)
  have hvol_eq : volume ((fun x : E => x - z) '' (K : Set E)) = volume (K : Set E) := by
    have hpre : (fun x : E => x - z) '' (K : Set E) = (fun x : E => z + x) ⁻¹' (K : Set E) := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [hpre, measure_preimage_add]
  have hfinB : volume (closedBall (0 : E) 1) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have htoReal := ENNReal.toReal_mono hfinB hle
  unfold mahlerVolumeAt mahlerVolume at htoReal
  rw [hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_pow] at htoReal
  exact htoReal

/-- Real-valued **Blaschke–Santaló Inequality** for origin-symmetric convex bodies. -/
theorem blaschke_santalo_symmetric_real [Nontrivial E] (K : ConvexBody E)
    (hsym : IsOriginSymmetric (K : Set E)) (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K : Set E) * volume.real (polarBody (K : Set E)) ≤
      volume.real (closedBall (0 : E) 1) ^ 2 := by
  have hle := blaschke_santalo_symmetric K hsym h0
  have hfinB : volume (closedBall (0 : E) 1) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have htoReal := ENNReal.toReal_mono hfinB hle
  unfold mahlerVolume at htoReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at htoReal
  exact htoReal

end BlaschkeSantalo

/-! ### 2. Urysohn's Inequality -/

section Urysohn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Urysohn's Inequality:**
for EVERY convex body `K : ConvexBody E` (with or without interior points) in any nontrivial
finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E ≥ 1`,
$$\left(\frac{\mathrm{vol}(K)}{\mathrm{vol}(\overline{B}(0, 1))}\right)^{1/d} \le w(K),$$
where `w(K) = meanWidth K` is the half mean breadth (`w(B(c, r)) = r`). -/
theorem urysohn_inequality [Nontrivial E] (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  by_cases hne : (interior (K : Set E)).Nonempty
  · obtain ⟨z, hz, hsant⟩ := blaschke_santalo_real K hne
    exact urysohn_of_santalo_at K hz hsant
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hvol0 : volume (K : Set E) = 0 := by
      have hfr : (K : Set E) = frontier (K : Set E) := by
        rw [frontier, K.isClosed.closure_eq, hne, sdiff_empty]
      rw [hfr]; exact K.convex.addHaar_frontier volume
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    rw [Measure.real, hvol0, ENNReal.toReal_zero, zero_div,
      Real.zero_rpow (one_div_ne_zero hd_pos.ne')]
    exact meanWidth_nonneg K

/-- **The Blaschke–Santaló Inequality (arbitrary additive Haar measure `μ`):**
`santaloMahlerVolume μ K ≤ μ (closedBall 0 1) ^ 2`. -/
theorem blaschke_santalo_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    santaloMahlerVolume μ (K : Set E) ≤ μ (closedBall (0 : E) 1) ^ 2 := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  rw [hμ, santaloMahlerVolume_smul_measure _ _ hc0 hc_top]
  simp only [smul_apply, smul_eq_mul, mul_pow]
  gcongr
  exact blaschke_santalo K hne

/-- **The Blaschke–Santaló Inequality (origin-symmetric, arbitrary additive Haar measure `μ`):**
`mahlerVolume μ K ≤ μ (closedBall 0 1) ^ 2`. -/
theorem blaschke_santalo_symmetric_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) (hsym : IsOriginSymmetric (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    mahlerVolume μ (K : Set E) ≤ μ (closedBall (0 : E) 1) ^ 2 := by
  obtain ⟨c, _, _, hμ⟩ := addHaar_eq_smul_volume μ
  rw [hμ]
  unfold mahlerVolume
  simp only [smul_apply, smul_eq_mul, mul_pow]
  have hmul :
      c * volume (K : Set E) * (c * volume (polarBody (K : Set E))) =
      c ^ 2 * mahlerVolume (volume : Measure E) (K : Set E) := by
    unfold mahlerVolume; ring
  rw [hmul]
  gcongr
  exact blaschke_santalo_symmetric K hsym h0

/-- **Urysohn's Inequality (arbitrary additive Haar measure `μ`):**
`(μ.real K / μ.real (closedBall 0 1)) ^ (1 / d) ≤ meanWidth K`. -/
theorem urysohn_inequality_addHaar (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    (K : ConvexBody E) :
    (μ.real (K : Set E) / μ.real (closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K := by
  obtain ⟨c, hc0, hc_top, hμ⟩ := addHaar_eq_smul_volume μ
  have hc_pos : (0 : ℝ) < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hratio : μ.real (K : Set E) / μ.real (closedBall (0 : E) 1) =
      volume.real (K : Set E) / volume.real (closedBall (0 : E) 1) := by
    rw [hμ]
    simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hc_pos.ne'
  rw [hratio]
  exact urysohn_inequality K

end Urysohn

end

end ConvexGeom
