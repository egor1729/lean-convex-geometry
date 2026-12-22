/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.ConformingTriangulation

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Lower Convex Envelopes and `V → H` Duality with Piecewise-Affine Maxima

For any finite lifted point set `S : Finset (E × ℝ)` in a finite-dimensional real inner product
space `E`, this module defines the lower convex envelope
`lowerEnvelope S x := sInf {t : ℝ | (x, t) ∈ convexHull ℝ S}` and proves its exact `V → H`
duality with irredundant finite maxima of affine functions (`piecewiseAffineMax`):

* `ConvexGeom.mem_convexHull_lowerEnvelope`, `ConvexGeom.convexOn_lowerEnvelope`,
  `ConvexGeom.le_lowerEnvelope_of_convexOn_le`: basic convexity and attainment properties.
* `ConvexGeom.exists_piecewiseAffineMax_eq_lowerEnvelope`: whenever the projected hull
  `P₀ = convexHull ℝ (Prod.fst '' S)` has nonempty interior, `lowerEnvelope S` agrees on `P₀`
  with an irredundant `piecewiseAffineMax p b` whose Laguerre cells each have nonempty interior
  in `P₀` and whose clipped extreme points all lie in `Prod.fst '' S`.
* `ConvexGeom.exists_piecewiseAffineMax_eq_lowerEnvelope_hPolyhedron`: H-polyhedron specialization
  yielding `laguerreVertices H p b ⊆ S.image Prod.fst`.
* `ConvexGeom.lowerEnvelope_laguerreVertices_eq`: converse duality showing every
  `piecewiseAffineMax p b` on a bounded `hPolyhedron H` is the lower convex envelope of its lifted
  clipped Laguerre vertices.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **lower convex envelope** of a finite lifted point set `S : Finset (E × ℝ)`:
`lowerEnvelope S x := sInf {t : ℝ | (x, t) ∈ convexHull ℝ (S : Set (E × ℝ))}`. -/
@[expose]
noncomputable def lowerEnvelope (S : Finset (E × ℝ)) (x : E) : ℝ :=
  sInf {t : ℝ | (x, t) ∈ convexHull ℝ (S : Set (E × ℝ))}

omit [FiniteDimensional ℝ E] in
private lemma bddBelow_fiber_convexHull (S : Finset (E × ℝ)) (x : E) :
    BddBelow {t : ℝ | (x, t) ∈ convexHull ℝ (S : Set (E × ℝ))} := by
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS Prod.snd, ?_⟩
    intro t ht
    have hsub : convexHull ℝ (S : Set (E × ℝ)) ⊆ {q : E × ℝ | S.inf' hS Prod.snd ≤ q.2} := by
      refine convexHull_min (fun q hq => Finset.inf'_le Prod.snd hq) ?_
      intro a ha b hb s t' hs ht' hst
      change S.inf' hS Prod.snd ≤ s * a.2 + t' * b.2
      have ha' : S.inf' hS Prod.snd ≤ a.2 := ha
      have hb' : S.inf' hS Prod.snd ≤ b.2 := hb
      have h1 := mul_le_mul_of_nonneg_left ha' hs
      have h2 := mul_le_mul_of_nonneg_left hb' ht'
      linarith [show (s + t') * S.inf' hS Prod.snd = S.inf' hS Prod.snd by rw [hst, one_mul]]
    exact hsub ht
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

omit [FiniteDimensional ℝ E] in
lemma lowerEnvelope_le_of_mem_convexHull {S : Finset (E × ℝ)} {x : E} {t : ℝ}
    (hxt : (x, t) ∈ convexHull ℝ (S : Set (E × ℝ))) :
    lowerEnvelope S x ≤ t :=
  csInf_le (bddBelow_fiber_convexHull S x) hxt

omit [FiniteDimensional ℝ E] in
lemma lowerEnvelope_le_of_mem {S : Finset (E × ℝ)} {q : E × ℝ} (hq : q ∈ S) :
    lowerEnvelope S q.1 ≤ q.2 :=
  lowerEnvelope_le_of_mem_convexHull (subset_convexHull ℝ _ hq)

omit [FiniteDimensional ℝ E] in
/-- For every `x` in the projected hull `conv(π(S))`, `(x, lowerEnvelope S x)` lies in `conv(S)`. -/
theorem mem_convexHull_lowerEnvelope {S : Finset (E × ℝ)} {x : E}
    (hx : x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))) :
    (x, lowerEnvelope S x) ∈ convexHull ℝ (S : Set (E × ℝ)) := by
  have hproj : Prod.fst '' convexHull ℝ (S : Set (E × ℝ)) =
      convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) :=
    (LinearMap.fst ℝ E ℝ).image_convexHull (S : Set (E × ℝ))
  rw [← hproj] at hx
  rcases hx with ⟨⟨x', t₀⟩, ht₀, rfl⟩
  set F : Set ℝ := {t : ℝ | (x', t) ∈ convexHull ℝ (S : Set (E × ℝ))}
  have hF_ne : F.Nonempty := ⟨t₀, ht₀⟩
  have hF_cl : IsClosed F :=
    ((S.finite_toSet.isCompact_convexHull ℝ).isClosed).preimage
      (continuous_const.prodMk continuous_id)
  exact hF_cl.csInf_mem hF_ne (bddBelow_fiber_convexHull S x')

omit [FiniteDimensional ℝ E] in
/-- `lowerEnvelope S` is convex on `conv(π(S))`. -/
theorem convexOn_lowerEnvelope (S : Finset (E × ℝ)) :
    ConvexOn ℝ (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))) (lowerEnvelope S) := by
  refine ⟨convex_convexHull ℝ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' := mem_convexHull_lowerEnvelope hx
  have hy' := mem_convexHull_lowerEnvelope hy
  have hcomb : (a • x + b • y, a * lowerEnvelope S x + b * lowerEnvelope S y) ∈
      convexHull ℝ (S : Set (E × ℝ)) :=
    (convex_convexHull ℝ _) hx' hy' ha hb hab
  exact lowerEnvelope_le_of_mem_convexHull hcomb

omit [FiniteDimensional ℝ E] in
/-- Any convex function lying below all lifted points of `S` lies below `lowerEnvelope S` on
`conv(π(S))`. -/
theorem le_lowerEnvelope_of_convexOn_le {S : Finset (E × ℝ)} {D : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ D f) (hSD : Prod.fst '' (S : Set (E × ℝ)) ⊆ D)
    (hle : ∀ q ∈ S, f q.1 ≤ q.2) {x : E}
    (hx : x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))) :
    f x ≤ lowerEnvelope S x := by
  have hmem := mem_convexHull_lowerEnvelope hx
  rw [Finset.convexHull_eq] at hmem
  rcases hmem with ⟨w, hw0, hw1, hcm⟩
  have hsum : ∑ q ∈ S, w q • q = (x, lowerEnvelope S x) := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hfst : ∑ q ∈ S, w q • q.1 = x := by
    have := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using this
  have hsnd : ∑ q ∈ S, w q * q.2 = lowerEnvelope S x := by
    have := congrArg Prod.snd hsum
    simpa [Prod.snd_sum] using this
  calc
    f x = f (S.centerMass w Prod.fst) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hfst]
    _ ≤ S.centerMass w (f ∘ Prod.fst) :=
        hf.map_centerMass_le hw0 (by linarith) fun q hq => hSD ⟨q, hq, rfl⟩
    _ = ∑ q ∈ S, w q * f q.1 := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
    _ ≤ ∑ q ∈ S, w q * q.2 :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hle q hq) (hw0 q hq)
    _ = lowerEnvelope S x := hsnd

omit [FiniteDimensional ℝ E] in
/-- Any affine function lying below all lifted points of `S` lies below `lowerEnvelope S`. -/
lemma affine_le_lowerEnvelope {S : Finset (E × ℝ)} {p : E} {b : ℝ}
    (hle : ∀ q ∈ S, ⟪p, q.1⟫ + b ≤ q.2) {x : E}
    (hx : x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))) :
    ⟪p, x⟫ + b ≤ lowerEnvelope S x := by
  have hconv : ConvexOn ℝ Set.univ (fun z : E => ⟪p, z⟫ + b) := by
    refine ⟨convex_univ, fun x _ y _ s t _ _ hst => ?_⟩
    simp only [inner_add_right, inner_smul_right, smul_eq_mul]
    linarith [show (s + t) * b = b by rw [hst, one_mul]]
  exact le_lowerEnvelope_of_convexOn_le hconv (subset_univ _) hle hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private noncomputable def liftedCap (S : Finset (E × ℝ)) (M : ℝ) : Finset (WithLp 2 (E × ℝ)) := by
  classical
  exact S.image (fun q => WithLp.toLp 2 q) ∪ S.image (fun q => WithLp.toLp 2 (q.1, M))

omit [FiniteDimensional ℝ E] in
private lemma inner_toLp_sub_eq (c u : WithLp 2 (E × ℝ)) (x : E) (t : ℝ) :
    ⟪WithLp.toLp 2 (x, t) - c, u⟫ =
      ⟪x, (WithLp.ofLp u).1⟫ + t * (WithLp.ofLp u).2 - ⟪c, u⟫ := by
  rw [inner_sub_left, WithLp.prod_inner_apply]
  change ⟪x, (WithLp.ofLp u).1⟫ + ⟪t, (WithLp.ofLp u).2⟫ - ⟪c, u⟫ = _
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

omit [FiniteDimensional ℝ E] in
private lemma mem_convexHull_liftedCap_of_S {S : Finset (E × ℝ)} {M : ℝ} {x : E} {t : ℝ}
    (hxt : (x, t) ∈ convexHull ℝ (S : Set (E × ℝ))) :
    WithLp.toLp 2 (x, t) ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) := by
  classical
  let toE : (E × ℝ) ≃ₗ[ℝ] WithLp 2 (E × ℝ) := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm
  have h1 : WithLp.toLp 2 (x, t) ∈ toE.toLinearMap '' convexHull ℝ (S : Set (E × ℝ)) :=
    ⟨(x, t), hxt, rfl⟩
  rw [toE.toLinearMap.image_convexHull] at h1
  exact convexHull_mono (by
    rintro _ ⟨q, hq, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))) h1

omit [FiniteDimensional ℝ E] in
private lemma mem_convexHull_liftedCap_top {S : Finset (E × ℝ)} {M : ℝ} {x : E}
    (hx : x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))) :
    WithLp.toLp 2 (x, M) ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) := by
  classical
  let ofE : WithLp 2 (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := WithLp.linearEquiv 2 ℝ (E × ℝ)
  let fstL : WithLp 2 (E × ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ ∘ₗ ofE.toLinearMap
  let sndL : WithLp 2 (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ ∘ₗ ofE.toLinearMap
  have hproj : Prod.fst '' convexHull ℝ (S : Set (E × ℝ)) =
      convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) :=
    (LinearMap.fst ℝ E ℝ).image_convexHull _
  rw [← hproj] at hx
  rcases hx with ⟨⟨x', t⟩, hxt, rfl⟩
  rw [Finset.convexHull_eq] at hxt
  rcases hxt with ⟨w, hw0, hw1, hcm⟩
  have hsum : ∑ q ∈ S, w q • q = (x', t) := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hfst : ∑ q ∈ S, w q • q.1 = x' := by
    have := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using this
  let f : E × ℝ → WithLp 2 (E × ℝ) := fun q => WithLp.toLp 2 (q.1, M)
  have hcomb : S.centerMass w f = WithLp.toLp 2 (x', M) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    apply WithLp.ofLp_injective
    ext
    · change fstL (∑ q ∈ S, w q • f q) = x'
      rw [map_sum]
      simpa [fstL, ofE, f] using hfst
    · change sndL (∑ q ∈ S, w q • f q) = M
      rw [map_sum]
      have hterm : ∀ q ∈ S, sndL (w q • f q) = w q * M := fun q _ => by
        rw [map_smul, smul_eq_mul]; rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hw1, one_mul]
  rw [← hcomb]
  exact (convex_convexHull ℝ _).centerMass_mem hw0 (by linarith) fun q hq =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))

omit [FiniteDimensional ℝ E] in
private lemma mem_interior_convexHull_liftedCap {S : Finset (E × ℝ)} {M : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ interior (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))))
    (hq_le : ∀ q ∈ S, q.2 ≤ M - 2) :
    WithLp.toLp 2 (x₀, M - 1) ∈
      interior (convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ)))) := by
  let c : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, M - 1)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_P : Metric.ball x₀ r ⊆ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) :=
    hball.trans interior_subset
  set ρ : ℝ := min r (1 / 2)
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  refine mem_interior.mpr ⟨Metric.ball c ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ⟩
  intro z hz
  have hz_dist : ‖z - c‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hnorm_sq :
      ‖z - c‖ ^ 2 = ‖(WithLp.ofLp z).1 - x₀‖ ^ 2 + |(WithLp.ofLp z).2 - (M - 1)| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    rfl
  have hx_norm : ‖(WithLp.ofLp z).1 - x₀‖ < r := by
    have h1 : ‖(WithLp.ofLp z).1 - x₀‖ ≤ ‖z - c‖ := by
      have hsq : ‖(WithLp.ofLp z).1 - x₀‖ ^ 2 ≤ ‖z - c‖ ^ 2 := by
        nlinarith [sq_nonneg |(WithLp.ofLp z).2 - (M - 1)|]
      nlinarith [norm_nonneg ((WithLp.ofLp z).1 - x₀), norm_nonneg (z - c)]
    exact h1.trans_lt (hz_dist.trans_le (min_le_left _ _))
  have ht_norm : |(WithLp.ofLp z).2 - (M - 1)| < 1 / 2 := by
    have h1 : |(WithLp.ofLp z).2 - (M - 1)| ≤ ‖z - c‖ := by
      have hsq : |(WithLp.ofLp z).2 - (M - 1)| ^ 2 ≤ ‖z - c‖ ^ 2 := by
        nlinarith [sq_nonneg ‖(WithLp.ofLp z).1 - x₀‖]
      nlinarith [abs_nonneg ((WithLp.ofLp z).2 - (M - 1)), norm_nonneg (z - c)]
    exact h1.trans_lt (hz_dist.trans_le (min_le_right _ _))
  have hxP : (WithLp.ofLp z).1 ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) :=
    hball_P (by simpa [Metric.mem_ball, dist_eq_norm] using hx_norm)
  have hlow_mem := mem_convexHull_lowerEnvelope hxP
  have hlow_le : lowerEnvelope S (WithLp.ofLp z).1 ≤ M - 2 := by
    have hsub : convexHull ℝ (S : Set (E × ℝ)) ⊆ {q : E × ℝ | q.2 ≤ M - 2} := by
      refine convexHull_min (fun q hq => hq_le q hq) ?_
      intro a ha b hb s t hs ht hst
      change s * a.2 + t * b.2 ≤ M - 2
      have ha' : a.2 ≤ M - 2 := ha
      have hb' : b.2 ≤ M - 2 := hb
      have h1 := mul_le_mul_of_nonneg_left ha' hs
      have h2 := mul_le_mul_of_nonneg_left hb' ht
      linarith [show (s + t) * (M - 2) = M - 2 by rw [hst, one_mul]]
    exact hsub hlow_mem
  set t_lo := lowerEnvelope S (WithLp.ofLp z).1
  set t := (WithLp.ofLp z).2
  have ht_lo_lt : t_lo < M := by linarith
  have ht_ge : t_lo ≤ t := by linarith [(abs_lt.mp ht_norm).1]
  have ht_le : t ≤ M := by linarith [(abs_lt.mp ht_norm).2]
  set α : ℝ := (M - t) / (M - t_lo)
  set β : ℝ := (t - t_lo) / (M - t_lo)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht_le) (sub_pos.mpr ht_lo_lt).le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht_ge) (sub_pos.mpr ht_lo_lt).le
  have hαβ : α + β = 1 := by
    dsimp only [α, β]; field_simp [(sub_pos.mpr ht_lo_lt).ne']; ring
  have hz_eq : z = α • WithLp.toLp 2 ((WithLp.ofLp z).1, t_lo) +
      β • WithLp.toLp 2 ((WithLp.ofLp z).1, M) := by
    apply WithLp.ofLp_injective
    ext
    · change (WithLp.ofLp z).1 = α • (WithLp.ofLp z).1 + β • (WithLp.ofLp z).1
      rw [← add_smul, hαβ, one_smul]
    · change t = α * t_lo + β * M
      dsimp only [α, β]; field_simp [(sub_pos.mpr ht_lo_lt).ne']; ring
  rw [hz_eq]
  exact (convex_convexHull ℝ _) (mem_convexHull_liftedCap_of_S hlow_mem)
    (mem_convexHull_liftedCap_top hxP) hα hβ hαβ

omit [FiniteDimensional ℝ E] in
private lemma liftedCap_lowerFacetNormals_nonempty {S : Finset (E × ℝ)} {M : ℝ} {x₀ : E}
    {F : Finset (WithLp 2 (E × ℝ))} (hM_ge : 2 ≤ M)
    (hq_ge : ∀ q ∈ S, -(M - 2) ≤ q.2)
    (hWM : ∀ q : WithLp 2 (E × ℝ),
      q ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) ↔
        ∀ u ∈ F, ⟪q - WithLp.toLp 2 (x₀, M - 1), u⟫ ≤ 1) :
    (F.filter fun u => (WithLp.ofLp u).2 < 0).Nonempty := by
  classical
  let c : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, M - 1)
  let q_bot : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, -(M + 1))
  have hnot : q_bot ∉ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) := by
    intro hmem
    have hsub : convexHull ℝ (liftedCap S M : Set _) ⊆
        {q : WithLp 2 (E × ℝ) | -(M - 2) ≤ (WithLp.ofLp q).2} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq1 | hq2
        · rcases Finset.mem_image.mp hq1 with ⟨r, hr, rfl⟩
          exact hq_ge r hr
        · rcases Finset.mem_image.mp hq2 with ⟨r, _, rfl⟩
          change -(M - 2) ≤ M; linarith
      · intro a ha b hb s t hs ht hst
        change -(M - 2) ≤ s * (WithLp.ofLp a).2 + t * (WithLp.ofLp b).2
        have ha' : -(M - 2) ≤ (WithLp.ofLp a).2 := ha
        have hb' : -(M - 2) ≤ (WithLp.ofLp b).2 := hb
        have h1 := mul_le_mul_of_nonneg_left ha' hs
        have h2 := mul_le_mul_of_nonneg_left hb' ht
        linarith [show (s + t) * (-(M - 2)) = -(M - 2) by rw [hst, one_mul]]
    have hge := hsub hmem
    change -(M - 2) ≤ -(M + 1) at hge
    linarith
  rw [hWM] at hnot
  push Not at hnot
  obtain ⟨u, huF, hu_gt⟩ := hnot
  refine ⟨u, Finset.mem_filter.mpr ⟨huF, ?_⟩⟩
  have hinner : ⟪q_bot - c, u⟫ = (-(M + 1) - (M - 1)) * (WithLp.ofLp u).2 := by
    rw [WithLp.prod_inner_apply]
    have h1 : (WithLp.ofLp (q_bot - c)).1 = 0 := by simp [q_bot, c]
    have h2 : (WithLp.ofLp (q_bot - c)).2 = -(M + 1) - (M - 1) := rfl
    rw [h1, h2, inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner] at hu_gt
  nlinarith

omit [FiniteDimensional ℝ E] in
private lemma lowerEnvelope_eq_piecewiseAffineMax_of_cap {S : Finset (E × ℝ)} {M : ℝ}
    {c : WithLp 2 (E × ℝ)} {F : Finset (WithLp 2 (E × ℝ))} {n : ℕ}
    {u : Fin (n + 1) → WithLp 2 (E × ℝ)}
    {p : Fin (n + 1) → E} {b : Fin (n + 1) → ℝ}
    (hq_le : ∀ q ∈ S, q.2 ≤ M - 2)
    (hu_mem : ∀ j, u j ∈ F)
    (hu_surj : ∀ v ∈ F, (WithLp.ofLp v).2 < 0 → ∃ j, u j = v)
    (hWM : ∀ q : WithLp 2 (E × ℝ),
      q ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) ↔ ∀ v ∈ F, ⟪q - c, v⟫ ≤ 1)
    (haff_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ ≤ 1 ↔ ⟪p j, x⟫ + b j ≤ t) :
    ∀ x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))),
      piecewiseAffineMax p b x = lowerEnvelope S x := by
  classical
  let ofE : WithLp 2 (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := WithLp.linearEquiv 2 ℝ (E × ℝ)
  let fstL : WithLp 2 (E × ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ ∘ₗ ofE.toLinearMap
  let sndL : WithLp 2 (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ ∘ₗ ofE.toLinearMap
  intro x hxP
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hmem := mem_convexHull_liftedCap_of_S (M := M) (mem_convexHull_lowerEnvelope hxP)
    exact (haff_iff j x (lowerEnvelope S x)).mp ((hWM _).mp hmem (u j) (hu_mem j))
  · set t₀ := piecewiseAffineMax p b x
    have htop_mem := mem_convexHull_liftedCap_top (M := M) hxP
    have ht₀_le_M : t₀ ≤ M := Finset.sup'_le _ _ fun j _ =>
      (haff_iff j x M).mp ((hWM _).mp htop_mem (u j) (hu_mem j))
    have hmem_cap : WithLp.toLp 2 (x, t₀) ∈ convexHull ℝ (liftedCap S M : Set _) := by
      rw [hWM]
      intro v hvF
      by_cases hv_neg : (WithLp.ofLp v).2 < 0
      · obtain ⟨j, rfl⟩ := hu_surj v hvF hv_neg
        rw [haff_iff]
        exact le_piecewiseAffineMax p b j x
      · push Not at hv_neg
        have htop_v := (hWM _).mp htop_mem v hvF
        rw [inner_toLp_sub_eq c v x t₀]
        rw [inner_toLp_sub_eq c v x M] at htop_v
        nlinarith
    rw [Finset.convexHull_eq] at hmem_cap
    rcases hmem_cap with ⟨w, hw0, hw1, hcm⟩
    have hlift : ∀ r ∈ liftedCap S M,
        ∃ q ∈ S, q.1 = (WithLp.ofLp r).1 ∧ q.2 ≤ (WithLp.ofLp r).2 := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr1 | hr2
      · rcases Finset.mem_image.mp hr1 with ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl, le_rfl⟩
      · rcases Finset.mem_image.mp hr2 with ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl, by linarith [hq_le q hq]⟩
    choose lift hlift_mem hlift_fst hlift_snd using
      fun r : liftedCap S M => hlift r.val r.property
    let t' : ℝ := ∑ r : liftedCap S M, w r.val * (lift r).2
    have hcm' : ∑ r : liftedCap S M, w r.val • r.val = WithLp.toLp 2 (x, t₀) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
      rw [Finset.univ_eq_attach, Finset.sum_attach (liftedCap S M) (fun r => w r • r)]
      exact hcm
    have hcomb_S : (x, t') ∈ convexHull ℝ (S : Set (E × ℝ)) := by
      have hfst' : ∑ r : liftedCap S M, w r.val • (lift r).1 = x := by
        have h := congrArg fstL hcm'
        rw [map_sum] at h
        simpa [fstL, ofE, hlift_fst] using h
      have hw1' : ∑ r : liftedCap S M, w r.val = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (liftedCap S M) w]; exact hw1
      have hcm_pair : Finset.univ.centerMass (fun r : liftedCap S M => w r.val) lift = (x, t') := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1']
        ext
        · simpa [Prod.fst_sum] using hfst'
        · simp [t', Prod.snd_sum]
      rw [← hcm_pair]
      exact (convex_convexHull ℝ _).centerMass_mem (fun r _ => hw0 r.val r.property)
        (by linarith) fun r _ => subset_convexHull ℝ _ (hlift_mem r)
    have ht'_le : t' ≤ t₀ := by
      have hsnd' : ∑ r : liftedCap S M, w r.val * (WithLp.ofLp r.val).2 = t₀ := by
        have h := congrArg sndL hcm'
        rw [map_sum] at h
        simpa [sndL, ofE] using h
      rw [← hsnd']
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hlift_snd r) (hw0 r.val r.property)
    exact (lowerEnvelope_le_of_mem_convexHull hcomb_S).trans ht'_le

private lemma interior_laguerreCell_nonempty_of_cap {S : Finset (E × ℝ)} {M : ℝ}
    {c : WithLp 2 (E × ℝ)} {S_shift : Finset (WithLp 2 (E × ℝ))} {n : ℕ}
    {u : Fin (n + 1) → WithLp 2 (E × ℝ)}
    {p : Fin (n + 1) → E} {b : Fin (n + 1) → ℝ}
    (hu_mem : ∀ j, u j ∈ facetNormals S_shift)
    (hWM : ∀ q : WithLp 2 (E × ℝ),
      q ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) ↔
        ∀ v ∈ facetNormals S_shift, ⟪q - c, v⟫ ≤ 1)
    (haff_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ ≤ 1 ↔ ⟪p j, x⟫ + b j ≤ t)
    (haff_eq_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ = 1 ↔ ⟪p j, x⟫ + b j = t) :
    ∀ j : Fin (n + 1),
      (interior (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) ∩
        laguerreCell p b j)).Nonempty := by
  classical
  let toE : (E × ℝ) ≃ₗ[ℝ] WithLp 2 (E × ℝ) := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm
  let ofE : WithLp 2 (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := WithLp.linearEquiv 2 ℝ (E × ℝ)
  let fstL : WithLp 2 (E × ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ ∘ₗ ofE.toLinearMap
  set F : Finset (WithLp 2 (E × ℝ)) := facetNormals S_shift
  intro j
  have huF : u j ∈ F := hu_mem j
  obtain ⟨z, hz_le, hz_gt⟩ := facetNormals_irredundant (S := S_shift) huF
  have hzu_pos : 0 < ⟪z, u j⟫ := lt_trans zero_lt_one hz_gt
  set s : ℝ := ⟪z, u j⟫⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hzu_pos
  have hs_lt1 : s < 1 := inv_lt_one_of_one_lt₀ hz_gt
  set q : WithLp 2 (E × ℝ) := c + s • z
  set x₁ : E := (WithLp.ofLp q).1
  have hq_u : ⟪q - c, u j⟫ = 1 := by
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hzu_pos.ne']
  have hq_strict : ∀ v ∈ F.erase (u j), ⟪q - c, v⟫ < 1 := fun v hv => by
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
    have hle := hz_le v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    calc
      s * ⟪z, v⟫ ≤ s * 1 := mul_le_mul_of_nonneg_left hle hs_pos.le
      _ < 1 := by linarith
  have hq_snd : (WithLp.ofLp q).2 = ⟪p j, x₁⟫ + b j :=
    ((haff_eq_iff j x₁ (WithLp.ofLp q).2).mp hq_u).symm
  let g : E → WithLp 2 (E × ℝ) := fun x => WithLp.toLp 2 (x, ⟪p j, x⟫ + b j)
  have hg_cont : Continuous g :=
    toE.toContinuousLinearEquiv.continuous.comp
      (continuous_id.prodMk ((continuous_const.inner continuous_id).add continuous_const))
  have hgx₁ : g x₁ = q := by
    apply WithLp.ofLp_injective; ext
    · rfl
    · exact hq_snd.symm
  let U : Set E := ⋂ v ∈ F.erase (u j), {x : E | ⟪g x - c, v⟫ < 1}
  have hU_open : IsOpen U := isOpen_biInter_finset fun v _ =>
    isOpen_lt ((hg_cont.sub continuous_const).inner continuous_const) continuous_const
  have hx₁U : x₁ ∈ U := by
    simp only [U, mem_iInter, Set.mem_ofPred_eq, hgx₁]
    exact hq_strict
  refine ⟨x₁, interior_maximal ?_ hU_open hx₁U⟩
  intro x hxU
  have hgx_cap : g x ∈ convexHull ℝ (liftedCap S M : Set _) := by
    rw [hWM]
    intro v hvF
    by_cases hvu : v = u j
    · subst hvu
      exact ((haff_eq_iff j x (⟪p j, x⟫ + b j)).mpr rfl).le
    · exact (mem_iInter₂.mp hxU v (Finset.mem_erase.mpr ⟨hvu, hvF⟩)).le
  have hxP : x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) := by
    have hproj : fstL '' convexHull ℝ (liftedCap S M : Set _) =
        convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) := by
      rw [fstL.image_convexHull]
      congr 1
      ext y
      simp only [liftedCap, Finset.coe_union, Finset.coe_image, Set.mem_image, mem_union,
        Finset.mem_coe, fstL, ofE, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply]
      constructor
      · rintro ⟨_, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩ <;> exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨WithLp.toLp 2 q, Or.inl ⟨q, hq, rfl⟩, rfl⟩
    rw [← hproj]
    exact ⟨g x, hgx_cap, rfl⟩
  refine ⟨hxP, fun k => ?_⟩
  exact (haff_iff k x (⟪p j, x⟫ + b j)).mp ((hWM _).mp hgx_cap (u k) (hu_mem k))

private lemma extremePoints_laguerreCell_subset_fst_of_cap {S : Finset (E × ℝ)} {M : ℝ}
    {c : WithLp 2 (E × ℝ)} {S_shift : Finset (WithLp 2 (E × ℝ))} {n : ℕ}
    {u : Fin (n + 1) → WithLp 2 (E × ℝ)}
    {p : Fin (n + 1) → E} {b : Fin (n + 1) → ℝ}
    (hS_shift : ∀ r ∈ S_shift, ∃ r' ∈ liftedCap S M, r' - c = r)
    (hshift_eq : convexHull ℝ (S_shift : Set (WithLp 2 (E × ℝ))) =
      (-c) +ᵥ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))))
    (hu_mem : ∀ j, u j ∈ facetNormals S_shift)
    (hWM : ∀ q : WithLp 2 (E × ℝ),
      q ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) ↔
        ∀ v ∈ facetNormals S_shift, ⟪q - c, v⟫ ≤ 1)
    (haff_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ ≤ 1 ↔ ⟪p j, x⟫ + b j ≤ t)
    (haff_eq_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ = 1 ↔ ⟪p j, x⟫ + b j = t)
    (hrepr : ∀ x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))),
      piecewiseAffineMax p b x = lowerEnvelope S x) :
    ∀ j : Fin (n + 1),
      (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) ∩
        laguerreCell p b j).extremePoints ℝ ⊆ Prod.fst '' (S : Set (E × ℝ)) := by
  classical
  set P₀ : Set E := convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))
  let ofE : WithLp 2 (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := WithLp.linearEquiv 2 ℝ (E × ℝ)
  let fstL : WithLp 2 (E × ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ ∘ₗ ofE.toLinearMap
  intro j v hv_ext
  have hvP : v ∈ P₀ := hv_ext.1.1
  have hvC : v ∈ laguerreCell p b j := hv_ext.1.2
  set t_v := ⟪p j, v⟫ + b j
  have ht_v : t_v = lowerEnvelope S v := by
    rw [← hrepr v hvP, piecewiseAffineMax_eq_on_laguerreCell hvC]
  set q_v : WithLp 2 (E × ℝ) := WithLp.toLp 2 (v, t_v)
  have hqv_cap : q_v ∈ convexHull ℝ (liftedCap S M : Set _) :=
    mem_convexHull_liftedCap_of_S (ht_v ▸ mem_convexHull_lowerEnvelope hvP)
  have huF : u j ∈ facetNormals S_shift := hu_mem j
  have hqv_tight : q_v - c ∈ polytopeFacet S_shift (u j) := by
    refine ⟨?_, (haff_eq_iff j v t_v).mpr rfl⟩
    rw [hshift_eq, Set.mem_vadd_set]
    exact ⟨q_v, hqv_cap, by simp [vadd_eq_add]; abel⟩
  rw [polytopeFacet_eq_convexHull_tightVertices (facetNormals_subset_polarBody S_shift huF),
    Finset.convexHull_eq] at hqv_tight
  rcases hqv_tight with ⟨w, hw0, hw1, hcm⟩
  have hproj_mem : ∀ r ∈ tightVertices S_shift (u j),
      (WithLp.ofLp (r + c)).1 ∈ P₀ ∩ laguerreCell p b j := by
    intro r hr
    rcases hS_shift r (tightVertices_subset S_shift (u j) hr) with ⟨r', hr'cap, rfl⟩
    have hr'_eq : r' - c + c = r' := sub_add_cancel _ _
    rw [hr'_eq]
    have hr'P : (WithLp.ofLp r').1 ∈ P₀ := by
      rcases Finset.mem_union.mp hr'cap with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
        exact subset_convexHull ℝ _ ⟨q, hq, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
        exact subset_convexHull ℝ _ ⟨q, hq, rfl⟩
    have hr'_u : ⟪r' - c, u j⟫ = 1 := (mem_tightVertices.mp hr).2
    have hr'_eq_aff : ⟪p j, (WithLp.ofLp r').1⟫ + b j = (WithLp.ofLp r').2 :=
      (haff_eq_iff j (WithLp.ofLp r').1 (WithLp.ofLp r').2).mp hr'_u
    refine ⟨hr'P, fun k => ?_⟩
    rw [hr'_eq_aff]
    exact (haff_iff k (WithLp.ofLp r').1 (WithLp.ofLp r').2).mp
      ((hWM _).mp (subset_convexHull ℝ _ hr'cap) (u k) (hu_mem k))
  have hex_pos : ∃ r ∈ tightVertices S_shift (u j), 0 < w r := by
    by_contra hall
    push Not at hall
    have h0 : ∑ r ∈ tightVertices S_shift (u j), w r = 0 :=
      Finset.sum_eq_zero fun r hr => le_antisymm (hall r hr) (hw0 r hr)
    linarith
  obtain ⟨r₀, hr₀, hwr₀⟩ := hex_pos
  have hv_sum : ∑ r ∈ tightVertices S_shift (u j), w r • (WithLp.ofLp (r + c)).1 = v := by
    have h1 : ∑ r ∈ tightVertices S_shift (u j), w r • (r + c) = q_v := by
      have hcm_eq : ∑ r ∈ tightVertices S_shift (u j), w r • r = q_v - c := by
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hw1] using hcm
      have hsum_add : ∑ r ∈ tightVertices S_shift (u j), w r • (r + c) =
          (∑ r ∈ tightVertices S_shift (u j), w r • r) +
            (∑ r ∈ tightVertices S_shift (u j), w r) • c := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [hsum_add, hcm_eq, hw1, one_smul, sub_add_cancel]
    have h2 := congrArg fstL h1
    rw [map_sum] at h2
    simpa [fstL, ofE, q_v] using h2
  have hr₀_eq_v : (WithLp.ofLp (r₀ + c)).1 = v := by
    by_cases hwr₀1 : w r₀ = 1
    · have hzero : ∀ r ∈ (tightVertices S_shift (u j)).erase r₀, w r = 0 := by
        intro r hr
        have hsum_rest : ∑ s ∈ (tightVertices S_shift (u j)).erase r₀, w s = 0 := by
          have := Finset.add_sum_erase _ w hr₀
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun s hs =>
          hw0 s (Finset.mem_of_mem_erase hs)).mp hsum_rest r hr
      rw [← Finset.add_sum_erase _ (fun r => w r • (WithLp.ofLp (r + c)).1) hr₀] at hv_sum
      have hrest0 : ∑ r ∈ (tightVertices S_shift (u j)).erase r₀,
          w r • (WithLp.ofLp (r + c)).1 = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [hzero r hr, zero_smul]
      rw [hrest0, add_zero, hwr₀1, one_smul] at hv_sum
      exact hv_sum
    · have hwr₀_lt1 : w r₀ < 1 := lt_of_le_of_ne
        (by rw [← hw1]; exact Finset.single_le_sum hw0 hr₀) hwr₀1
      set rest_w : ℝ := 1 - w r₀
      have hrest_pos : 0 < rest_w := sub_pos.mpr hwr₀_lt1
      set y : E := rest_w⁻¹ • ∑ r ∈ (tightVertices S_shift (u j)).erase r₀,
        w r • (WithLp.ofLp (r + c)).1
      have hy_mem : y ∈ P₀ ∩ laguerreCell p b j := by
        have hconv_cell : Convex ℝ (P₀ ∩ laguerreCell p b j) :=
          (convex_convexHull ℝ _).inter (convex_laguerreCell p b j)
        have hsum_rest : ∑ r ∈ (tightVertices S_shift (u j)).erase r₀, w r = rest_w := by
          have := Finset.add_sum_erase _ w hr₀
          linarith
        have hy_cm : ((tightVertices S_shift (u j)).erase r₀).centerMass
            (fun r => w r / rest_w) (fun r => (WithLp.ofLp (r + c)).1) = y := by
          rw [Finset.centerMass_eq_of_sum_1]
          · dsimp only [y]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [div_eq_inv_mul, mul_smul]
          · rw [← Finset.sum_div, hsum_rest, div_self hrest_pos.ne']
        rw [← hy_cm]
        exact hconv_cell.centerMass_mem
          (fun r hr => div_nonneg (hw0 r (Finset.mem_of_mem_erase hr)) hrest_pos.le)
          (by rw [← Finset.sum_div, hsum_rest, div_self hrest_pos.ne']; exact zero_lt_one)
          fun r hr => hproj_mem r (Finset.mem_of_mem_erase hr)
      have hopen : v ∈ openSegment ℝ ((WithLp.ofLp (r₀ + c)).1) y := by
        refine ⟨w r₀, rest_w, hwr₀, hrest_pos, by ring, ?_⟩
        dsimp only [y]
        rw [smul_smul, mul_inv_cancel₀ hrest_pos.ne', one_smul]
        exact (Finset.add_sum_erase _ (fun r => w r • (WithLp.ofLp (r + c)).1) hr₀).trans hv_sum
      exact hv_ext.2 (hproj_mem r₀ hr₀) hy_mem hopen
  rcases hS_shift r₀ (tightVertices_subset S_shift (u j) hr₀) with ⟨r', hr'cap, hr'_eq⟩
  have hr'v : (WithLp.ofLp r').1 = v := by
    have : r₀ + c = r' := by rw [← hr'_eq, sub_add_cancel]
    rwa [← this]
  rcases Finset.mem_union.mp hr'cap with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩
    exact ⟨q, hq, hr'v⟩
  · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
    exact ⟨q, hq, hr'v⟩

/-- **`V → H` Duality for Lower Convex Envelopes:**
Given any finite lifted point set `S : Finset (E × ℝ)` whose projected hull
`P₀ = convexHull ℝ (Prod.fst '' S)` has nonempty interior, there exists an irredundant finite
family of affine functions `(p, b)` on `Fin (n + 1)` such that:
1. `piecewiseAffineMax p b x = lowerEnvelope S x` for all `x ∈ P₀`;
2. every Laguerre cell `P₀ ∩ laguerreCell p b j` has nonempty interior;
3. every extreme point of `P₀ ∩ laguerreCell p b j` lies in `Prod.fst '' S`. -/
theorem exists_piecewiseAffineMax_eq_lowerEnvelope {S : Finset (E × ℝ)}
    (hint : (interior (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))))).Nonempty) :
    ∃ (n : ℕ) (p : Fin (n + 1) → E) (b : Fin (n + 1) → ℝ),
      (∀ x ∈ convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))),
        piecewiseAffineMax p b x = lowerEnvelope S x) ∧
      (∀ j : Fin (n + 1),
        (interior (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) ∩
          laguerreCell p b j)).Nonempty) ∧
      (∀ j : Fin (n + 1),
        (convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) ∩
          laguerreCell p b j).extremePoints ℝ ⊆ Prod.fst '' (S : Set (E × ℝ))) := by
  classical
  set P₀ : Set E := convexHull ℝ (Prod.fst '' (S : Set (E × ℝ)))
  obtain ⟨x₀, hx₀⟩ := hint
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : P₀ = ∅ := by simp [P₀, hemp]
    have hx0P : x₀ ∈ P₀ := interior_subset hx₀
    rw [this] at hx0P
    exact hx0P
  set M : ℝ := S.sup' hS_ne (fun q => |q.2|) + 2
  have hM_ge : 2 ≤ M := by
    obtain ⟨q₀, hq₀⟩ := hS_ne
    have := abs_nonneg q₀.2
    have := Finset.le_sup' (f := fun r : E × ℝ => |r.2|) hq₀
    linarith
  have hq_le : ∀ q ∈ S, q.2 ≤ M - 2 := fun q hq => by
    have h1 := le_abs_self q.2
    have h2 := Finset.le_sup' (f := fun r : E × ℝ => |r.2|) hq
    linarith
  have hq_ge : ∀ q ∈ S, -(M - 2) ≤ q.2 := fun q hq => by
    have h1 := neg_abs_le q.2
    have h2 := Finset.le_sup' (f := fun r : E × ℝ => |r.2|) hq
    linarith
  let c : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, M - 1)
  have hc_int : c ∈ interior (convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ)))) :=
    mem_interior_convexHull_liftedCap hx₀ hq_le
  let S_shift : Finset (WithLp 2 (E × ℝ)) := (liftedCap S M).image (fun q => q - c)
  have hS_shift : ∀ r ∈ S_shift, ∃ r' ∈ liftedCap S M, r' - c = r := fun r hr =>
    Finset.mem_image.mp hr
  have hshift_eq : convexHull ℝ (S_shift : Set (WithLp 2 (E × ℝ))) =
      (-c) +ᵥ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) := by
    have : (S_shift : Set (WithLp 2 (E × ℝ))) =
        (-c) +ᵥ (liftedCap S M : Set (WithLp 2 (E × ℝ))) := by
      ext q; simp only [S_shift, Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, by abel⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, by abel⟩
    rw [this, convexHull_vadd]
  have h0_int : (0 : WithLp 2 (E × ℝ)) ∈ interior (convexHull ℝ (S_shift : Set _)) := by
    rw [hshift_eq, interior_vadd]
    exact ⟨c, hc_int, by simp⟩
  set F : Finset (WithLp 2 (E × ℝ)) := facetNormals S_shift
  have hWM : ∀ q : WithLp 2 (E × ℝ),
      q ∈ convexHull ℝ (liftedCap S M : Set (WithLp 2 (E × ℝ))) ↔ ∀ u ∈ F, ⟪q - c, u⟫ ≤ 1 := by
    intro q
    have hiff : q - c ∈ convexHull ℝ (S_shift : Set _) ↔
        q ∈ convexHull ℝ (liftedCap S M : Set _) := by
      rw [hshift_eq, Set.mem_vadd_set]
      constructor
      · rintro ⟨r, hr, hrc⟩
        have : q = r := by
          have := congrArg (· + c) hrc
          simpa [vadd_eq_add, sub_add_cancel, add_comm] using this.symm
        rwa [this]
      · intro hq; exact ⟨q, hq, by simp [vadd_eq_add]; abel⟩
    rw [← hiff, weyl_minkowski_halfspaces h0_int]
    rfl
  set F_low : Finset (WithLp 2 (E × ℝ)) := F.filter fun u => (WithLp.ofLp u).2 < 0
  have hFlow_ne : F_low.Nonempty :=
    liftedCap_lowerFacetNormals_nonempty hM_ge hq_ge hWM
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hFlow_ne).ne'
  let e : Fin (n + 1) ≃ F_low := (finCongr hn.symm).trans F_low.equivFin.symm
  let u : Fin (n + 1) → WithLp 2 (E × ℝ) := fun j => (e j).val
  have hu_mem : ∀ j, u j ∈ F := fun j => (Finset.mem_filter.mp (e j).property).1
  have hu_surj : ∀ v ∈ F, (WithLp.ofLp v).2 < 0 → ∃ j, u j = v := fun v hvF hv_neg =>
    ⟨e.symm ⟨v, Finset.mem_filter.mpr ⟨hvF, hv_neg⟩⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let p : Fin (n + 1) → E := fun j => (-((WithLp.ofLp (u j)).2))⁻¹ • (WithLp.ofLp (u j)).1
  let b : Fin (n + 1) → ℝ := fun j => (-((WithLp.ofLp (u j)).2))⁻¹ * (-(1 + ⟪c, u j⟫))
  have hu2_neg : ∀ j : Fin (n + 1), (WithLp.ofLp (u j)).2 < 0 := fun j =>
    (Finset.mem_filter.mp (e j).property).2
  have hp_expr : ∀ (j : Fin (n + 1)) (x : E),
      ⟪p j, x⟫ + b j =
        (-((WithLp.ofLp (u j)).2))⁻¹ * (⟪x, (WithLp.ofLp (u j)).1⟫ - (1 + ⟪c, u j⟫)) :=
    fun j x => by
      dsimp only [p, b]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]; ring
  have haff_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ ≤ 1 ↔ ⟪p j, x⟫ + b j ≤ t := fun j x t => by
    have hu_pos : 0 < -((WithLp.ofLp (u j)).2) := neg_pos.mpr (hu2_neg j)
    rw [inner_toLp_sub_eq c (u j) x t, hp_expr j x, inv_mul_le_iff₀ hu_pos]
    constructor <;> intro h <;> linarith
  have haff_eq_iff : ∀ (j : Fin (n + 1)) (x : E) (t : ℝ),
      ⟪WithLp.toLp 2 (x, t) - c, u j⟫ = 1 ↔ ⟪p j, x⟫ + b j = t := fun j x t => by
    have hu_pos : 0 < -((WithLp.ofLp (u j)).2) := neg_pos.mpr (hu2_neg j)
    rw [inner_toLp_sub_eq c (u j) x t, hp_expr j x, inv_mul_eq_iff_eq_mul₀ hu_pos.ne']
    constructor <;> intro h <;> linarith
  have hrepr : ∀ x ∈ P₀, piecewiseAffineMax p b x = lowerEnvelope S x :=
    lowerEnvelope_eq_piecewiseAffineMax_of_cap hq_le hu_mem hu_surj hWM haff_iff
  exact ⟨n, p, b, hrepr,
    interior_laguerreCell_nonempty_of_cap hu_mem hWM haff_iff haff_eq_iff,
    extremePoints_laguerreCell_subset_fst_of_cap hS_shift hshift_eq hu_mem hWM haff_iff
      haff_eq_iff hrepr⟩

/-- Corollary for a bounded H-polyhedron `hPolyhedron H = conv(π(S))`: the clipped Laguerre
vertices `laguerreVertices H p b` lie in `Prod.fst '' S` and satisfy
`(laguerreVertices H p b).card ≤ S.card`. -/
theorem exists_piecewiseAffineMax_eq_lowerEnvelope_hPolyhedron
    {H : Finset (E × ℝ)} {S : Finset (E × ℝ)}
    (hdom : convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) = hPolyhedron H)
    (hint : (interior (hPolyhedron H)).Nonempty) :
    ∃ (n : ℕ) (p : Fin (n + 1) → E) (b : Fin (n + 1) → ℝ),
      (∀ x ∈ hPolyhedron H, piecewiseAffineMax p b x = lowerEnvelope S x) ∧
      (∀ j : Fin (n + 1), (interior (hPolyhedron H ∩ laguerreCell p b j)).Nonempty) ∧
      (laguerreVertices H p b : Set E) ⊆ Prod.fst '' (S : Set (E × ℝ)) ∧
      (laguerreVertices H p b).card ≤ S.card := by
  classical
  obtain ⟨n, p, b, hrepr, hint_cell, hext⟩ :=
    exists_piecewiseAffineMax_eq_lowerEnvelope (hdom.symm ▸ hint)
  have hsub : laguerreVertices H p b ⊆ S.image Prod.fst := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    have hv_ext : v ∈ (hPolyhedron H ∩ laguerreCell p b j).extremePoints ℝ :=
      mem_clippedLaguerreVertices.mp hvj
    have hv_img := hext j (hdom.symm ▸ hv_ext)
    rcases hv_img with ⟨q, hq, rfl⟩
    exact Finset.mem_image_of_mem Prod.fst hq
  refine ⟨n, p, b, fun x hx => hrepr x (hdom.symm ▸ hx),
    fun j => hdom ▸ hint_cell j, ?_, (Finset.card_le_card hsub).trans Finset.card_image_le⟩
  intro v hv
  simpa [Finset.coe_image] using Finset.coe_subset.mpr hsub hv

/-- Converse duality: every `piecewiseAffineMax p b` on a bounded `hPolyhedron H` equals the
lower convex envelope of its lifted clipped Laguerre vertices. -/
theorem lowerEnvelope_laguerreVertices_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Finset (E × ℝ)} (hb : Bornology.IsBounded (hPolyhedron H))
    (p : ι → E) (b : ι → ℝ) :
    let S : Finset (E × ℝ) := by
      classical exact (laguerreVertices H p b).image fun v => (v, piecewiseAffineMax p b v)
    convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) = hPolyhedron H ∧
      ∀ x ∈ hPolyhedron H, lowerEnvelope S x = piecewiseAffineMax p b x := by
  classical
  intro S
  have hproj_eq : Prod.fst '' (S : Set (E × ℝ)) = (laguerreVertices H p b : Set E) := by
    ext x
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ => h ▸ hv,
      fun hx => ⟨(x, piecewiseAffineMax p b x), ⟨x, hx, rfl⟩, rfl⟩⟩
  have hhull : convexHull ℝ (Prod.fst '' (S : Set (E × ℝ))) = hPolyhedron H := by
    rw [hproj_eq]
    apply Set.Subset.antisymm
    · refine convexHull_min (fun v hv => ?_) (convex_hPolyhedron H)
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨i, _, hvi⟩
      have hv_in : v ∈ convexHull ℝ (clippedLaguerreVertices H p b i : Set E) :=
        subset_convexHull ℝ _ hvi
      rw [convexHull_clippedLaguerreVertices hb] at hv_in
      exact hv_in.1
    · intro x hxH
      have hxU : x ∈ ⋃ i : ι, laguerreCell p b i := by rw [iUnion_laguerreCell_eq_univ]; trivial
      rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
      have hx_cell : x ∈ convexHull ℝ (clippedLaguerreVertices H p b i : Set E) := by
        rw [convexHull_clippedLaguerreVertices hb]; exact ⟨hxH, hxi⟩
      exact convexHull_mono (Finset.coe_subset.mpr
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))) hx_cell
  refine ⟨hhull, fun x hxH => le_antisymm ?_ ?_⟩
  · have hxU : x ∈ ⋃ i : ι, laguerreCell p b i := by rw [iUnion_laguerreCell_eq_univ]; trivial
    rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
    have hx_cell : x ∈ convexHull ℝ (clippedLaguerreVertices H p b i : Set E) := by
      rw [convexHull_clippedLaguerreVertices hb]; exact ⟨hxH, hxi⟩
    rw [Finset.convexHull_eq] at hx_cell
    rcases hx_cell with ⟨w, hw0, hw1, hcm⟩
    have hsum_v : ∑ v ∈ clippedLaguerreVertices H p b i, w v • v = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have hmem_S : (x, piecewiseAffineMax p b x) ∈ convexHull ℝ (S : Set (E × ℝ)) := by
      let g : E → E × ℝ := fun v => (v, piecewiseAffineMax p b v)
      have hcm_g : (clippedLaguerreVertices H p b i).centerMass w g =
          (x, piecewiseAffineMax p b x) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        ext
        · simpa [g, Prod.fst_sum] using hsum_v
        · rw [Prod.snd_sum]
          change ∑ v ∈ clippedLaguerreVertices H p b i, w v * piecewiseAffineMax p b v = _
          rw [piecewiseAffineMax_eq_on_laguerreCell hxi]
          have hpt : ∀ v ∈ clippedLaguerreVertices H p b i,
              w v * piecewiseAffineMax p b v = w v * (⟪p i, v⟫ + b i) := fun v hv => by
            have hv_in : v ∈ hPolyhedron H ∩ laguerreCell p b i := by
              rw [← convexHull_clippedLaguerreVertices hb]; exact subset_convexHull ℝ _ hv
            rw [piecewiseAffineMax_eq_on_laguerreCell hv_in.2]
          rw [Finset.sum_congr rfl hpt]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
          rw [← hsum_v, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => by rw [inner_smul_right]
      rw [← hcm_g]
      exact (convex_convexHull ℝ _).centerMass_mem hw0 (by linarith) fun v hv =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
    exact lowerEnvelope_le_of_mem_convexHull hmem_S
  · refine le_lowerEnvelope_of_convexOn_le (convexOn_piecewiseAffineMax p b)
      (subset_univ _) (fun q hq => ?_) (hhull.symm ▸ hxH)
    rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
    exact le_rfl

end

end ConvexGeom
