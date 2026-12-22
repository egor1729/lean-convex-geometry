/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.ConformingTriangulation
public import ConvexGeom.Polytope.GnomonicApproximation
public import ConvexGeom.Polytope.LowerEnvelope

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polytopal Approximation Error and Tangent-Chart Rescaling Tools

This module defines vertex-constrained polytopal approximation error in the symmetric-difference
metric for convex bodies in `ℝ^d`, together with shared geometric and analytic tools used in
asymptotic polytopal approximation of the Euclidean ball:

## Main definitions

* `ConvexGeom.vertexPolytopes`: polytopes `conv V` in `ℝ^d` with `1 ≤ V.card ≤ N`.
* `ConvexGeom.symmDiffRelErr`: relative symmetric-difference volume error `|K △ P| / |K|`.
* `ConvexGeom.bestVertexErr`: optimal error `inf_{P ∈ 𝒫_d(N)} |K △ P| / |K|`.
* `ConvexGeom.chartAffineEquiv`: affine chart `x ↦ Φ (c + a • x)` into `(ℝ ∙ u₀)ᗮ`.

## Main results

* `ConvexGeom.setIntegral_chart_image`: change of variables `∫_{chart '' A} f = a^m ∫_A f ∘ chart`.
* `ConvexGeom.isConformingTriangulation_chart_image`: affine pushforward of conforming
  triangulations.
* `ConvexGeom.lowerEnvelope_chart_rescale` & `ConvexGeom.lowerEnvelope_chart_pullback`:
  quadratic rescaling of `lowerEnvelope` under `chartAffineEquiv`.
* `ConvexGeom.jensen_rpow_neg_two_div`: Jensen's inequality for `t ↦ t^{-2/m}` on `(0, ∞)`.
* `ConvexGeom.closedBall_subset_of_gauge_halfspace_le`: Hahn–Banach halfspace gauge criterion for
  inner ball inclusion.
-/

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Vertex Polytopes and Symmetric-Difference Approximation Error -/

section Definitions

/-- `𝒫_d(N)`: polytopes in `ℝ^d` with at most `N` vertices, i.e., convex hulls of nonempty
finite sets of at most `N` points. -/
@[expose]
def vertexPolytopes (d N : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {P | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
    V.Nonempty ∧ V.card ≤ N ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))}

/-- Relative symmetric-difference volume error `|K △ P| / |K|`. -/
@[expose]
noncomputable def symmDiffRelErr {d : ℕ}
    (K P : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  volume.real (symmDiff K P) / volume.real K

/-- Best relative symmetric-difference error of approximating `K ⊆ ℝ^d` by a polytope with
at most `N` vertices. -/
@[expose]
noncomputable def bestVertexErr {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) : ℝ :=
  sInf (symmDiffRelErr K '' vertexPolytopes d N)

lemma symmDiffRelErr_nonneg {d : ℕ} (K P : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ symmDiffRelErr K P :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma vertexPolytopes_nonempty {d N : ℕ} (hN : 1 ≤ N) :
    (vertexPolytopes d N).Nonempty :=
  ⟨convexHull ℝ (({(0 : EuclideanSpace ℝ (Fin d))} : Finset _) : Set _),
    {(0 : EuclideanSpace ℝ (Fin d))}, Finset.singleton_nonempty _, by simpa using hN, rfl⟩

lemma bestVertexErr_nonneg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    0 ≤ bestVertexErr K N :=
  Real.sInf_nonneg fun _ ⟨P, _, hP⟩ => hP ▸ symmDiffRelErr_nonneg K P

lemma bestVertexErr_le_of_mem {d N : ℕ} {K P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ vertexPolytopes d N) :
    bestVertexErr K N ≤ symmDiffRelErr K P :=
  csInf_le ⟨0, fun _ ⟨Q, _, hQ⟩ => hQ ▸ symmDiffRelErr_nonneg K Q⟩ ⟨P, hP, rfl⟩

end Definitions

/-! ### 2. Tangent-Chart Rescaling, Jensen, and Halfspace Gauge Helpers -/

section SharedHelpers

/-- The orthogonal complement of a unit vector in `ℝ^d` (`d ≥ 2`) has dimension `d - 1`. -/
lemma finrank_orth_eq {d : ℕ} (hd : 2 ≤ d) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : ‖u₀‖ = 1) : Module.finrank ℝ (ℝ ∙ u₀)ᗮ = d - 1 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
  have h2 : Module.finrank ℝ (ℝ ∙ u₀) = 1 :=
    finrank_span_singleton fun h => by rw [h, norm_zero] at hu₀; norm_num at hu₀
  rw [finrank_euclideanSpace_fin] at h1; omega

/-- `ℝ^d` is nontrivial whenever `d ≥ 2`. -/
lemma nontrivial_euclidean_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => by
    have := congrArg norm h
    rw [norm_zero, EuclideanSpace.orthonormal_single.1 _] at this; norm_num at this⟩⟩

/-- The unit closed ball in `ℝ^d` (`d ≥ 2`) has strictly positive finite volume. -/
lemma volume_real_closedBall_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_two_le hd
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨by rw [Measure.addHaar_closedBall_eq_addHaar_ball]
            exact Metric.measure_ball_pos volume _ one_pos,
         (isCompact_closedBall _ _).measure_lt_top⟩

/-- Affine equivalence `x ↦ Φ (c + a • x)` from `ℝ^m` to `(ℝ ∙ u₀)ᗮ`. -/
@[expose]
noncomputable def chartAffineEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {u₀ : E}
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (c : EuclideanSpace ℝ (Fin m)) {a : ℝ} (ha : 0 < a) :
    EuclideanSpace ℝ (Fin m) ≃ᵃ[ℝ] (ℝ ∙ u₀)ᗮ where
  toFun x := Φ (c + a • x)
  invFun y := a⁻¹ • (Φ.symm y - c)
  left_inv x := by
    simp only [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ ha.ne', one_smul]
  right_inv y := by
    simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel,
      LinearIsometryEquiv.apply_symm_apply]
  linear :=
    { toFun := fun v => Φ (a • v)
      invFun := fun w => a⁻¹ • Φ.symm w
      left_inv := fun v => by
        simp only [LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ ha.ne',
          one_smul]
      right_inv := fun w => by
        simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
          LinearIsometryEquiv.apply_symm_apply]
      map_add' := fun v₁ v₂ => by rw [smul_add, map_add]
      map_smul' := fun r v => by rw [smul_comm, map_smul, RingHom.id_apply] }
  map_vadd' p v := by
    change Φ (c + a • (v + p)) = Φ (a • v) + Φ (c + a • p)
    rw [smul_add, ← map_add]
    congr 1; abel

/-- Change of variables `∫_{chart '' A} f = a^m * ∫_A (f ∘ chart)`. -/
lemma setIntegral_chart_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {u₀ : E} (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (c : EuclideanSpace ℝ (Fin m)) {a : ℝ} (ha : 0 < a)
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) (f : (ℝ ∙ u₀)ᗮ → ℝ) :
    ∫ y in (fun x => Φ (c + a • x)) '' A, f y = a ^ m * ∫ x in A, f (Φ (c + a • x)) := by
  have heq : (fun x => Φ (c + a • x)) '' A = Φ '' ((fun x => c + a • x) '' A) := by
    rw [← Set.image_comp]; rfl
  rw [heq, Φ.measurePreserving.setIntegral_image_emb Φ.toHomeomorph.measurableEmbedding]
  have hB : MeasurableSet ((fun x => c + a • x) '' A) := by
    let e : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin m) :=
      (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha.ne').unit).trans (Homeomorph.addLeft c)
    exact e.measurableEmbedding.measurableSet_image.mpr hA
  rw [← integral_indicator hB, ← integral_indicator hA]
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (fun z => ((fun x => c + a • x) '' A).indicator (fun w => f (Φ w)) (c + z)) a (hR := ha.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, integral_add_left_eq_self] at h1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m),
      ((fun x => c + a • x) '' A).indicator (fun w => f (Φ w)) (c + a • x) =
        A.indicator (fun x => f (Φ (c + a • x))) x := fun x => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem (show c + a • x ∈ (fun x => c + a • x) '' A from ⟨x, hx, rfl⟩),
        Set.indicator_of_mem hx]
    · have hnot : c + a • x ∉ (fun x => c + a • x) '' A := by
        rintro ⟨x', hx', hEq⟩
        exact hx ((smul_right_injective _ ha.ne' (add_left_cancel hEq)) ▸ hx')
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
  simp_rw [hpt] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_pos ha m).ne', one_mul]

open Classical in
/-- Pushing a conforming triangulation forward along `chartAffineEquiv` preserves conformity. -/
lemma isConformingTriangulation_chart_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {u₀ : E}
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (c : EuclideanSpace ℝ (Fin m)) {a : ℝ} (ha : 0 < a)
    {D : Set (EuclideanSpace ℝ (Fin m))} {T : Finset (Finset (EuclideanSpace ℝ (Fin m)))}
    (hT : IsConformingTriangulation D T) :
    let chart := fun x => Φ (c + a • x)
    let T' : Finset (Finset (ℝ ∙ u₀)ᗮ) := T.image fun σ => σ.image chart
    IsConformingTriangulation (chart '' D) T' ∧
      triangVertices T' = (triangVertices T).image chart := by
  let A := chartAffineEquiv Φ c ha
  have hA_eq : (fun x => Φ (c + a • x)) = A := rfl
  have hA_aff : (fun x => Φ (c + a • x)) = A.toAffineMap := rfl
  have hdim : Module.finrank ℝ (ℝ ∙ u₀)ᗮ = m := by
    rw [← LinearEquiv.finrank_eq Φ.toLinearEquiv, finrank_euclideanSpace_fin]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ' hσ'
    rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
    rw [hA_eq, Finset.card_image_of_injective σ A.injective, hT.card_eq σ hσ,
      finrank_euclideanSpace_fin, hdim]
  · intro σ' hσ'
    rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
    let σ' : Finset (ℝ ∙ u₀)ᗮ := σ.image A
    let e : σ ≃ σ' :=
      Equiv.ofBijective (fun x => ⟨A x.val, Finset.mem_image_of_mem A x.property⟩)
        ⟨fun _ _ h => Subtype.ext (A.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ => by
           rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hcomp : ((↑) : σ' → (ℝ ∙ u₀)ᗮ) ∘ e = A ∘ ((↑) : σ → EuclideanSpace ℝ (Fin m)) := rfl
    have hind : AffineIndependent ℝ (A ∘ ((↑) : σ → EuclideanSpace ℝ (Fin m))) :=
      (hT.affineIndependent σ hσ).map' A.toAffineMap A.injective
    exact (affineIndependent_equiv e).mp (hcomp ▸ hind)
  · rw [← hT.iUnion_eq, Set.image_iUnion₂]
    ext y; simp only [mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hy⟩
      rw [Finset.coe_image, hA_aff, ← AffineMap.image_convexHull A.toAffineMap] at hy
      exact ⟨σ, hσ, hy⟩
    · rintro ⟨σ, hσ, hy⟩
      refine ⟨σ.image A, ⟨σ, hσ, rfl⟩, ?_⟩
      change y ∈ A.toAffineMap '' convexHull ℝ (σ : Set _) at hy
      rw [Finset.coe_image]
      change y ∈ convexHull ℝ (A.toAffineMap '' (σ : Set _))
      rwa [← AffineMap.image_convexHull A.toAffineMap]
  · intro σ₁' hσ₁' σ₂' hσ₂'
    rcases Finset.mem_image.mp hσ₁' with ⟨σ₁, hσ₁, rfl⟩
    rcases Finset.mem_image.mp hσ₂' with ⟨σ₂, hσ₂, rfl⟩
    have hA_inj : Function.Injective A.toAffineMap := A.injective
    simp only [Finset.coe_image, hA_aff]
    rw [← AffineMap.image_convexHull A.toAffineMap, ← AffineMap.image_convexHull A.toAffineMap,
      ← Set.image_inter hA_inj, hT.inter_eq σ₁ hσ₁ σ₂ hσ₂,
      ← Set.image_inter hA_inj, ← AffineMap.image_convexHull A.toAffineMap]
  · ext y; simp only [mem_triangVertices, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hy⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact ⟨v, ⟨σ, hσ, hv⟩, rfl⟩
    · rintro ⟨v, ⟨σ, hσ, hv⟩, rfl⟩
      exact ⟨σ.image A, ⟨σ, hσ, rfl⟩, Finset.mem_image_of_mem A hv⟩

/-- Bidirectional quadratic rescaling of `lowerEnvelope` along `chart x = Φ (c + a • x)`.
The lifted affine equivalence `(x, t) ↦ (chart x, a² t + 2 a ⟪c, x⟫ + ‖c‖²)` satisfies
`lowerEnvelope S' (chart x) - ‖chart x‖² = a² (lowerEnvelope S x - ‖x‖²)`. -/
lemma lowerEnvelope_chart_rescale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ} {u₀ : E}
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (c : EuclideanSpace ℝ (Fin m)) {a : ℝ} (ha : 0 < a)
    (S : Finset (EuclideanSpace ℝ (Fin m) × ℝ)) :
    let chart := fun x => Φ (c + a • x)
    let lift := fun q : EuclideanSpace ℝ (Fin m) × ℝ =>
      (chart q.1, a ^ 2 * q.2 + 2 * a * ⟪c, q.1⟫ + ‖c‖ ^ 2)
    let S' : Finset ((ℝ ∙ u₀)ᗮ × ℝ) := by classical exact S.image lift
    S'.card ≤ S.card ∧
    convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ))) =
      chart '' convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) ∧
    (∀ x ∈ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))),
      lowerEnvelope S' (chart x) =
        a ^ 2 * lowerEnvelope S x + 2 * a * ⟪c, x⟫ + ‖c‖ ^ 2 ∧
      lowerEnvelope S' (chart x) - ‖(chart x : E)‖ ^ 2 = a ^ 2 * (lowerEnvelope S x - ‖x‖ ^ 2)) ∧
    (∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
      A ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) →
      ∫ y in chart '' A, |lowerEnvelope S' y - ‖(y : E)‖ ^ 2| =
        a ^ (m + 2) * ∫ x in A, |lowerEnvelope S x - ‖x‖ ^ 2|) := by
  classical
  let A := chartAffineEquiv Φ c ha
  let L : (EuclideanSpace ℝ (Fin m) × ℝ) ≃ᵃ[ℝ] ((ℝ ∙ u₀)ᗮ × ℝ) :=
    { toFun := fun q => (A q.1, a ^ 2 * q.2 + 2 * a * ⟪c, q.1⟫ + ‖c‖ ^ 2)
      invFun := fun r =>
        (A.symm r.1, (a ^ 2)⁻¹ * (r.2 - 2 * a * ⟪c, A.symm r.1⟫ - ‖c‖ ^ 2))
      left_inv := fun ⟨x, t⟩ => by
        apply Prod.ext
        · exact A.symm_apply_apply x
        · simp only [A.symm_apply_apply]; field_simp [ha.ne']; ring
      right_inv := fun ⟨y, s⟩ => by
        apply Prod.ext
        · exact A.apply_symm_apply y
        · field_simp [ha.ne']; ring
      linear :=
        { toFun := fun q => (A.linear q.1, a ^ 2 * q.2 + 2 * a * ⟪c, q.1⟫)
          invFun := fun r =>
            (A.linear.symm r.1, (a ^ 2)⁻¹ * (r.2 - 2 * a * ⟪c, A.linear.symm r.1⟫))
          left_inv := fun ⟨x, t⟩ => by
            apply Prod.ext
            · exact A.linear.symm_apply_apply x
            · simp only [A.linear.symm_apply_apply]; field_simp [ha.ne']; ring
          right_inv := fun ⟨y, s⟩ => by
            apply Prod.ext
            · exact A.linear.apply_symm_apply y
            · field_simp [ha.ne']; ring
          map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ => by
            apply Prod.ext
            · exact map_add A.linear x₁ x₂
            · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
          map_smul' := fun r ⟨x, t⟩ => by
            apply Prod.ext
            · exact map_smul A.linear r x
            · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply,
                smul_eq_mul]; ring }
      map_vadd' := fun ⟨x, t⟩ ⟨v, s⟩ => by
        apply Prod.ext
        · exact A.map_vadd x v
        · change a ^ 2 * (s + t) + 2 * a * ⟪c, v + x⟫ + ‖c‖ ^ 2 =
            (a ^ 2 * s + 2 * a * ⟪c, v⟫) + (a ^ 2 * t + 2 * a * ⟪c, x⟫ + ‖c‖ ^ 2)
          rw [inner_add_right]; ring }
  set S' : Finset ((ℝ ∙ u₀)ᗮ × ℝ) := S.image L
  have hfst : Prod.fst '' (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ)) =
      A '' (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, S', Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨x, t, hxt, hEq⟩, rfl⟩
      exact ⟨x, ⟨x, t, hxt, rfl⟩, congrArg Prod.fst hEq⟩
    · rintro ⟨_, ⟨x, t, hxt, rfl⟩, rfl⟩
      exact ⟨A x, (L (x, t)).2, ⟨x, t, hxt, rfl⟩, rfl⟩
  have hdom : convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ))) =
      A '' convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) := by
    rw [hfst]
    exact (AffineMap.image_convexHull A.toAffineMap _).symm
  have hchL : convexHull ℝ (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ)) =
      L '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)) := by
    rw [show (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ)) = L '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)) by
      simp [S']]
    exact (AffineMap.image_convexHull L.toAffineMap _).symm
  have hval : ∀ x ∈ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))),
      lowerEnvelope S' (A x) = a ^ 2 * lowerEnvelope S x + 2 * a * ⟪c, x⟫ + ‖c‖ ^ 2 ∧
      lowerEnvelope S' (A x) - ‖(A x : E)‖ ^ 2 = a ^ 2 * (lowerEnvelope S x - ‖x‖ ^ 2) := by
    intro x hx
    have hnorm_sq : ‖(A x : E)‖ ^ 2 = ‖c‖ ^ 2 + 2 * a * ⟪c, x⟫ + a ^ 2 * ‖x‖ ^ 2 := by
      have h1 : ‖(A x : E)‖ = ‖c + a • x‖ := Φ.norm_map (c + a • x)
      rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha, inner_smul_right]; ring
    have heq : lowerEnvelope S' (A x) =
        a ^ 2 * lowerEnvelope S x + 2 * a * ⟪c, x⟫ + ‖c‖ ^ 2 := by
      apply le_antisymm
      · refine lowerEnvelope_le_of_mem_convexHull ?_
        rw [hchL]; exact ⟨(x, lowerEnvelope S x), mem_convexHull_lowerEnvelope hx, rfl⟩
      · have hmem' : (A x, lowerEnvelope S' (A x)) ∈
            L '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)) :=
          hchL ▸ mem_convexHull_lowerEnvelope (hdom ▸ ⟨x, hx, rfl⟩)
        rcases hmem' with ⟨⟨x₁, t₁⟩, hxt₁, hEq⟩
        have hx₁ : x₁ = x := A.injective (congrArg Prod.fst hEq)
        have ht₁ : lowerEnvelope S' (A x) = a ^ 2 * t₁ + 2 * a * ⟪c, x₁⟫ + ‖c‖ ^ 2 :=
          (congrArg Prod.snd hEq).symm
        subst hx₁
        have hle : lowerEnvelope S x₁ ≤ t₁ := lowerEnvelope_le_of_mem_convexHull hxt₁
        nlinarith [sq_pos_of_pos ha]
    exact ⟨heq, by linarith⟩
  refine ⟨Finset.card_image_le, hdom, hval, fun Aset hAmeas hAsub => ?_⟩
  rw [setIntegral_chart_image Φ c ha hAmeas]
  have hcongr : ∀ x ∈ Aset, |lowerEnvelope S' (A x) - ‖(A x : E)‖ ^ 2| =
      a ^ 2 * |lowerEnvelope S x - ‖x‖ ^ 2| := fun x hx => by
    rw [(hval x (hAsub hx)).2, abs_mul, abs_of_pos (sq_pos_of_pos ha)]
  change a ^ m * ∫ x in Aset, |lowerEnvelope S' (A x) - ‖(A x : E)‖ ^ 2| = _
  rw [setIntegral_congr_fun hAmeas hcongr, integral_const_mul, ← mul_assoc, ← pow_add]

/-- Pullback corollary of `lowerEnvelope_chart_rescale`: lifting `S'` back via `L⁻¹` gives `S`
on `ℝ^m` with `S.card ≤ S'.card` and the exact same rescaling identity. -/
lemma lowerEnvelope_chart_pullback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ} {u₀ : E}
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ u₀)ᗮ)
    (c : EuclideanSpace ℝ (Fin m)) {a : ℝ} (ha : 0 < a)
    (S' : Finset ((ℝ ∙ u₀)ᗮ × ℝ)) :
    let chart := fun x => Φ (c + a • x)
    ∃ S : Finset (EuclideanSpace ℝ (Fin m) × ℝ),
      S.card ≤ S'.card ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin m)),
        chart '' A ⊆ convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ))) →
        A ⊆ convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)))) ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet A →
        chart '' A ⊆ convexHull ℝ (Prod.fst '' (S' : Set ((ℝ ∙ u₀)ᗮ × ℝ))) →
        a ^ (m + 2) * ∫ x in A, |lowerEnvelope S x - ‖x‖ ^ 2| =
          ∫ y in chart '' A, |lowerEnvelope S' y - ‖(y : E)‖ ^ 2|) := by
  classical
  let A := chartAffineEquiv Φ c ha
  let invL : ((ℝ ∙ u₀)ᗮ × ℝ) → (EuclideanSpace ℝ (Fin m) × ℝ) := fun r =>
    (A.symm r.1, (a ^ 2)⁻¹ * (r.2 - 2 * a * ⟪c, A.symm r.1⟫ - ‖c‖ ^ 2))
  let S : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := S'.image invL
  have hpush : S.image (fun q => (Φ (c + a • q.1),
      a ^ 2 * q.2 + 2 * a * ⟪c, q.1⟫ + ‖c‖ ^ 2)) = S' := by
    ext r; simp only [Finset.mem_image, S, invL]
    constructor
    · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
      convert hr₀ using 1
      apply Prod.ext
      · exact A.apply_symm_apply r₀.1
      · field_simp [ha.ne']; ring
    · intro hr
      refine ⟨invL r, ⟨r, hr, rfl⟩, ?_⟩
      apply Prod.ext
      · exact A.apply_symm_apply r.1
      · dsimp only [invL]; field_simp [ha.ne']; ring
  obtain ⟨_, hdom, _, hint⟩ := lowerEnvelope_chart_rescale Φ c ha S
  dsimp only at hdom hint
  rw [hpush] at hdom hint
  refine ⟨S, Finset.card_image_le, fun B hB x hx => ?_, fun B hBmeas hB => ?_⟩
  · have hmem : A x ∈ A '' convexHull ℝ (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) :=
      hdom ▸ hB ⟨x, hx, rfl⟩
    rcases hmem with ⟨x', hx', hEq⟩
    exact (A.injective hEq) ▸ hx'
  · exact (hint B hBmeas (fun x hx => by
      have hmem : A x ∈ A '' convexHull ℝ
          (Prod.fst '' (S : Set (EuclideanSpace ℝ (Fin m) × ℝ))) := hdom ▸ hB ⟨x, hx, rfl⟩
      rcases hmem with ⟨x', hx', hEq⟩; exact (A.injective hEq) ▸ hx')).symm

/-- Jensen's inequality for `t ↦ t^{-2/m}` on `Ioi 0`: if `∀ k, 0 < x k` and `∑ k, x k ≤ B`, then
`K * (B / K)^{-2/m} ≤ ∑ k, (x k)^{-2/m}`. -/
lemma jensen_rpow_neg_two_div {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    {x : Fin K → ℝ} (hx : ∀ k, 0 < x k) {B : ℝ} (hsum : ∑ k : Fin K, x k ≤ B) :
    (K : ℝ) * (B / (K : ℝ)) ^ (-(2 : ℝ) / (m : ℝ)) ≤
      ∑ k : Fin K, (x k) ^ (-(2 : ℝ) / (m : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_pos : 0 < ∑ k : Fin K, x k :=
    Finset.sum_pos (fun k _ => hx k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hB_pos : 0 < B := lt_of_lt_of_le hsum_pos hsum
  set t₀ : ℝ := B / (K : ℝ)
  have ht₀_pos : 0 < t₀ := div_pos hB_pos hK_pos
  set p : ℝ := 2 / (m : ℝ)
  have hp_pos : 0 < p := by positivity
  have h1p_pos : 0 < 1 + p := by linarith
  have hpt : ∀ k : Fin K, 1 - p * (x k / t₀ - 1) ≤ (x k / t₀) ^ (-p) := fun k => by
    set u := x k / t₀
    have hu_pos : 0 < u := div_pos (hx k) ht₀_pos
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 / (1 + p)) (w₂ := p / (1 + p)) (p₁ := u ^ (-p)) (p₂ := u)
      (by positivity) (by positivity) (Real.rpow_nonneg hu_pos.le _) hu_pos.le
      (by field_simp [h1p_pos.ne'])
    have hprod1 : (u ^ (-p)) ^ (1 / (1 + p)) * u ^ (p / (1 + p)) = 1 := by
      rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos,
        show (-p) * (1 / (1 + p)) + p / (1 + p) = 0 by field_simp [h1p_pos.ne']; ring,
        Real.rpow_zero]
    rw [hprod1] at ham
    have hmul := mul_le_mul_of_nonneg_left ham h1p_pos.le
    have hrhs : (1 + p) * (1 / (1 + p) * u ^ (-p) + p / (1 + p) * u) = u ^ (-p) + p * u := by
      field_simp [h1p_pos.ne']
    linarith
  have hsum_u : ∑ k : Fin K, (x k / t₀) ≤ (K : ℝ) := by
    rw [← Finset.sum_div, div_le_iff₀ ht₀_pos]
    calc ∑ k : Fin K, x k ≤ B := hsum
      _ = (K : ℝ) * (B / (K : ℝ)) := (mul_div_cancel₀ B hK_pos.ne').symm
  have hsum_le : (K : ℝ) ≤ ∑ k : Fin K, (x k / t₀) ^ (-p) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h1
    nlinarith
  have ht₀_pow_pos : 0 < t₀ ^ (-p) := Real.rpow_pos_of_pos ht₀_pos (-p)
  calc (K : ℝ) * t₀ ^ (-(2 : ℝ) / (m : ℝ))
      = (K : ℝ) * t₀ ^ (-p) := by rw [neg_div]
    _ ≤ (∑ k : Fin K, (x k / t₀) ^ (-p)) * t₀ ^ (-p) :=
        mul_le_mul_of_nonneg_right hsum_le ht₀_pow_pos.le
    _ = ∑ k : Fin K, (x k) ^ (-(2 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Real.mul_rpow (div_nonneg (hx k).le ht₀_pos.le) ht₀_pos.le,
          div_mul_cancel₀ _ ht₀_pos.ne', neg_div]

/-- Hahn–Banach halfspace gauge criterion for inner ball inclusion:
if `P` is compact, convex, nonempty, and every supporting halfspace `{z | ⟪z, ξ⟫ ≤ t}` (`0 < t < R`,
`‖ξ‖ = 1`) containing `P` satisfies `gauge {z | ⟪z, ξ⟫ ≤ t} ξ ≤ R⁻¹`, then `closedBall 0 R ⊆ P`. -/
lemma closedBall_subset_of_gauge_halfspace_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hP_conv : Convex ℝ P) (hP_closed : IsClosed P) (hP_ne : P.Nonempty)
    {R : ℝ} (hR : 0 < R)
    (hhalf : ∀ (ξ : sphere (0 : E) 1) (t : ℝ), 0 < t → t < R →
      (∀ p ∈ P, ⟪p, ξ.val⟫ ≤ t) → gauge {z : E | ⟪z, ξ.val⟫ ≤ t} ξ.val ≤ R⁻¹) :
    closedBall (0 : E) R ⊆ P := by
  intro x hx
  by_contra hxP
  obtain ⟨f, s, hPs, hfx⟩ := geometric_hahn_banach_closed_point hP_conv hP_closed hxP
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hf_eq : ∀ z : E, f z = ⟪z, v⟫ := fun z => by
    rw [real_inner_comm]; simp [v, InnerProductSpace.toDual_symm_apply]
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hv_ne : v ≠ 0 := fun hv0 => by
    have h1 := hPs p₀ hp₀; rw [hf_eq, hv0, inner_zero_right] at h1
    rw [hf_eq, hv0, inner_zero_right] at hfx; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let ξ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
  have hξ_norm : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  have hs_lt : s / ‖v‖ < R := by
    have h1 : s / ‖v‖ < ⟪x, ξ.val⟫ := by
      dsimp only [ξ]; rw [inner_smul_right, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hv_pos]
      rwa [← hf_eq x]
    have h2 : ⟪x, ξ.val⟫ ≤ R :=
      (real_inner_le_norm x ξ.val).trans
        (by rw [hξ_norm, mul_one]; exact mem_closedBall_zero_iff.mp hx)
    linarith
  set t : ℝ := max (s / ‖v‖) (R / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (half_pos hR) (le_max_right _ _)
  have htR : t < R := max_lt hs_lt (half_lt_self hR)
  have hP_le_t : ∀ p ∈ P, ⟪p, ξ.val⟫ ≤ t := fun p hp => by
    have h1 : ⟪p, ξ.val⟫ < s / ‖v‖ := by
      dsimp only [ξ]; rw [inner_smul_right, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hv_pos]
      have := hPs p hp; rwa [hf_eq p] at this
    exact h1.le.trans (le_max_left _ _)
  have hgauge_ge : t⁻¹ ≤ gauge {z : E | ⟪z, ξ.val⟫ ≤ t} ξ.val := by
    refine le_csInf ⟨t⁻¹, inv_pos.mpr ht0, t • ξ.val, ?_, ?_⟩ ?_
    · change ⟪t • ξ.val, ξ.val⟫ ≤ t
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ_norm, one_pow,
        mul_one]
    · dsimp only; rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    · rintro r ⟨hr_pos, z, hz, hEq⟩
      dsimp only at hEq
      have h1 : ⟪r • z, ξ.val⟫ ≤ r * t := by
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_le_mul_of_nonneg_left hz hr_pos.le
      rw [hEq, real_inner_self_eq_norm_sq, hξ_norm, one_pow] at h1
      exact (inv_le_iff_one_le_mul₀' ht0).mpr (by linarith)
  have hlt_inv : R⁻¹ < t⁻¹ := (inv_lt_inv₀ hR ht0).mpr htR
  exact not_lt_of_ge (hhalf ξ t ht0 htR hP_le_t) (hlt_inv.trans_le hgauge_ge)

/-- If `‖u₀‖ = 1` and `U ⊆ (ℝ ∙ u₀)ᗮ` is open, then `hyperplaneFullCone u₀ 1 U` is open. -/
lemma isOpen_hyperplaneFullCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {U : Set (ℝ ∙ u₀)ᗮ} (hU : IsOpen U) :
    IsOpen (hyperplaneFullCone u₀ 1 U) := by
  have heq : hyperplaneFullCone u₀ 1 U =
      {x : E | 0 < ⟪x, u₀⟫} ∩ gnomonicProj u₀ ⁻¹' U := by
    ext x; simp only [hyperplaneFullCone, hyperplaneRayCone, mem_inter_iff, mem_ofPred_eq,
      mem_preimage, mem_Ioi, one_smul]
    constructor
    · rintro ⟨t, ht, y, hyU, rfl⟩
      have hin : ⟪t • (u₀ + (y : E)), u₀⟫ = t := by
        rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hu₀, one_pow, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property, add_zero,
            mul_one]
      rw [hin, gnomonicProj_smul_add hu₀ ht.ne' y]; exact ⟨ht, hyU⟩
    · rintro ⟨hx_pos, hxU⟩
      exact ⟨⟪x, u₀⟫, hx_pos, gnomonicProj u₀ x, hxU, by
        rw [gnomonicProj_val hu₀ hx_pos.ne', smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]⟩
  rw [heq]
  have hopen1 : IsOpen {x : E | 0 < ⟪x, u₀⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx_pos, hxU⟩
  have hcont : ContinuousAt (gnomonicProj u₀) x :=
    ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto.continuous.continuousAt).comp
      (((continuous_id.inner continuous_const).continuousAt.inv₀ hx_pos.ne').smul continuousAt_id)
  exact Filter.inter_mem (hopen1.mem_nhds hx_pos) (hcont.preimage_mem_nhds (hU.mem_nhds hxU))

/-- Membership characterization of `hyperplaneRadialProj u₀ h K` in terms of
`hyperplaneRadialPoint`. -/
lemma mem_hyperplaneRadialProj_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {h : ℝ} (hh : 0 < h) {K : Set (ℝ ∙ u₀)ᗮ}
    {u : sphere (0 : E) 1} :
    u ∈ hyperplaneRadialProj u₀ h K ↔ ∃ y ∈ K, hyperplaneRadialPoint hu₀ hh y = u := by
  have hpos : ∀ y : (ℝ ∙ u₀)ᗮ, 0 < ‖h • u₀ + (y : E)‖ := fun y => by
    have hsq : ‖h • u₀ + (y : E)‖ ^ 2 = h ^ 2 + ‖(y : E)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hh, hu₀, mul_one,
        inner_smul_left, RCLike.conj_to_real,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property, mul_zero, mul_zero,
          add_zero]
    exact norm_pos_iff.mpr fun h0 => by
      rw [h0, norm_zero] at hsq; nlinarith [sq_pos_of_pos hh, sq_nonneg ‖(y : E)‖]
  constructor
  · rintro ⟨t, ht, y, hy, hu_eq⟩
    refine ⟨y, hy, Subtype.ext ?_⟩
    have ht_eq : t = ‖h • u₀ + (y : E)‖⁻¹ := by
      have h1 := congrArg norm hu_eq
      rw [mem_sphere_zero_iff_norm.mp u.property, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h1
      exact eq_inv_of_mul_eq_one_left h1.symm
    simp only [hyperplaneRadialPoint, ← ht_eq, hu_eq]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨‖h • u₀ + (y : E)‖⁻¹, inv_pos.mpr (hpos y), y, hy, rfl⟩

/-- Compactness of the radial projection `hyperplaneRadialProj u₀ 1 K` for compact `K`. -/
lemma isCompact_hyperplaneRadialProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) {K : Set (ℝ ∙ u₀)ᗮ} (hK : IsCompact K) :
    IsCompact (hyperplaneRadialProj u₀ 1 K) := by
  have heq : hyperplaneRadialProj u₀ 1 K = hyperplaneRadialPoint hu₀ one_pos '' K := by
    ext u; exact mem_hyperplaneRadialProj_iff hu₀ one_pos
  rw [heq]; exact hK.image (continuous_hyperplaneRadialPoint hu₀ one_pos)

/-- If `‖u₀‖ = 1`, `hyperplaneRadialPoint hu₀ one_pos` is injective. -/
lemma hyperplaneRadialPoint_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    Function.Injective (hyperplaneRadialPoint hu₀ one_pos) := fun y₁ y₂ hEq => by
  have h := congrArg (fun u : sphere (0 : E) 1 => gnomonicProj u₀ u.val) hEq
  simpa [gnomonicProj_hyperplaneRadialPoint hu₀] using h

/-- Two disjoint compact subsets `A, B ⊆ sphere (0 : E) 1` have strictly positive angular
separation `θ > 0`: `⟪a, b⟫ ≤ 1 - θ` for all `a ∈ A, b ∈ B`. -/
theorem exists_angular_sep_of_compact_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set (sphere (0 : E) 1)}
    (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ a ∈ A, ∀ b ∈ B, ⟪a.val, b.val⟫ ≤ 1 - θ := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, one_pos, fun _ _ _ h => h.elim⟩
  let f : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ := fun p => 1 - ⟪p.1.val, p.2.val⟫
  have hf_cont : Continuous f :=
    continuous_const.sub ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
    (hA.prod hB).exists_isMinOn (hAne.prod hBne) hf_cont.continuousOn
  have hne : a₀.val ≠ b₀.val := fun heq => Set.disjoint_left.mp hdisj ha₀ (Subtype.ext heq ▸ hb₀)
  have hnorm_pos : 0 < ‖a₀.val - b₀.val‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have ha₀n : ‖a₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp a₀.property
  have hb₀n : ‖b₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp b₀.property
  have hθ_pos : 0 < f (a₀, b₀) := by
    dsimp only [f]
    have hsq : ‖a₀.val - b₀.val‖ ^ 2 = 2 * (1 - ⟪a₀.val, b₀.val⟫) := by
      rw [norm_sub_sq_real, ha₀n, hb₀n]; ring
    linarith
  refine ⟨f (a₀, b₀), hθ_pos, fun a ha b hb => ?_⟩
  have hle : f (a₀, b₀) ≤ f (a, b) := hmin ⟨ha, hb⟩
  dsimp only [f] at hle; linarith

/-- Two disjoint compact subsets `A, B ⊆ sphere (0 : E) 1` have strictly positive Euclidean
separation `ρ > 0`: `ρ ≤ ‖a - b‖` for all `a ∈ A, b ∈ B`. -/
theorem exists_dist_sep_of_compact_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set (sphere (0 : E) 1)}
    (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ A, ∀ b ∈ B, ρ ≤ ‖a.val - b.val‖ := by
  obtain ⟨θ, hθ, hsep⟩ := exists_angular_sep_of_compact_disjoint hA hB hdisj
  refine ⟨Real.sqrt (2 * θ), Real.sqrt_pos.mpr (by linarith), fun a ha b hb => ?_⟩
  have han : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hbn : ‖b.val‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have hsq : ‖a.val - b.val‖ ^ 2 = 2 * (1 - ⟪a.val, b.val⟫) := by
    rw [norm_sub_sq_real, han, hbn]; ring
  rw [Real.sqrt_le_left (norm_nonneg _)]
  linarith [hsep a ha b hb]

/-- If `x₁ ∈ interior S` and `x₂ ∉ interior S`, the closed segment `[x₁, x₂]` meets `frontier S`. -/
lemma exists_mem_segment_frontier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {x₁ x₂ : F} (hx₁ : x₁ ∈ interior S) (hx₂ : x₂ ∉ interior S) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, (1 - t₀) • x₁ + t₀ • x₂ ∈ frontier S := by
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • x₁ + t • x₂ ∈ interior S}
  have hT_ne : T.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by simpa using hx₁⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht => ht.1.2⟩
  set t₀ := sSup T
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hT_bdd ⟨left_mem_Icc.mpr zero_le_one, by simpa using hx₁⟩,
     csSup_le hT_ne fun _ ht => ht.1.2⟩
  refine ⟨t₀, ht₀_mem, Metric.mem_closure_iff.mpr fun ε hε => ?_, fun hy_int => ?_⟩
  · have hex : ∃ t ∈ T, t₀ - ε / (‖x₂ - x₁‖ + 1) < t := by
      by_contra hall; push Not at hall
      have hle : t₀ ≤ t₀ - ε / (‖x₂ - x₁‖ + 1) := csSup_le hT_ne hall
      have : 0 < ε / (‖x₂ - x₁‖ + 1) := by positivity
      linarith
    rcases hex with ⟨t, htT, ht_gt⟩
    have ht_le : t ≤ t₀ := le_csSup hT_bdd htT
    refine ⟨(1 - t) • x₁ + t • x₂, interior_subset htT.2, ?_⟩
    rw [dist_eq_norm, show ((1 - t₀) • x₁ + t₀ • x₂) - ((1 - t) • x₁ + t • x₂) =
        (t₀ - t) • (x₂ - x₁) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le)]
    calc (t₀ - t) * ‖x₂ - x₁‖ ≤ (t₀ - t) * (‖x₂ - x₁‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht_le)
      _ < (ε / (‖x₂ - x₁‖ + 1)) * (‖x₂ - x₁‖ + 1) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h1 => hx₂ (by simpa [h1] using hy_int)
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp
      (isOpen_interior.preimage (by fun_prop : Continuous fun t : ℝ => (1 - t) • x₁ + t • x₂))
      t₀ hy_int
    let t' := min 1 (t₀ + δ' / 2)
    have ht'_gt : t₀ < t' := lt_min ht₀_lt (by linarith)
    exact not_lt_of_ge (le_csSup hT_bdd ⟨⟨by linarith [ht₀_mem.1], min_le_left _ _⟩,
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
                linarith [min_le_right 1 (t₀ + δ' / 2)])⟩) ht'_gt

/-- Every compact set of measure zero in `ℝ^m` has `cthickening` measure tending to `0`. -/
lemma exists_cthickening_volume_lt {m : ℕ} {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF_comp : IsCompact F) (hF_null : volume F = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ volume (Metric.cthickening ρ F) < ENNReal.ofReal ε := by
  let U : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n => Metric.cthickening (1 / ((n : ℝ) + 1)) F
  have hU0_fin : volume (U 0) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hF_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    have hsub : U 0 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) (max R 0 + 2) := fun x hx => by
      rw [Metric.mem_cthickening_iff] at hx
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · simp at hx
      · have hdist : Metric.infDist x F ≤ 1 := by
          simpa [Metric.infDist, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (0 + 1))]
            using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
        obtain ⟨y, hyF, hy_eq⟩ := hF_comp.exists_infDist_eq_dist hFne x
        have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hyF)).trans (le_max_left _ _)
        rw [mem_closedBall_zero_iff]
        calc ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
          _ = Metric.infDist x F + ‖y‖ := by rw [← dist_eq_norm, hy_eq]
          _ ≤ max R 0 + 2 := by linarith
    exact ((measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hiInter : (⋂ n : ℕ, U n) = F := Subset.antisymm (fun x hx => by
    rw [← hF_comp.isClosed.closure_eq, Metric.mem_closure_iff_infEDist_zero]
    by_contra hne
    obtain ⟨r, hr0, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x F := by
      rcases eq_or_ne (Metric.infEDist x F) ⊤ with htop | hfin
      · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have hp := ENNReal.toReal_pos hne hfin
        exact ⟨(Metric.infEDist x F).toReal / 2, half_pos hp,
          ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)).trans_eq
            (ENNReal.ofReal_toReal hfin)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
    exact not_lt_of_ge ((Metric.mem_cthickening_iff.mp (mem_iInter.mp hx n)).trans
      (ENNReal.ofReal_le_ofReal hn.le)) hr_lt)
    (subset_iInter fun _ => Metric.self_subset_cthickening _)
  have htend : Tendsto (fun n => volume (U n)) atTop (𝓝 0) := by
    rw [← hF_null, ← hiInter]
    exact tendsto_measure_iInter_atTop
      (fun _ => Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
      (fun _ _ hle => Metric.cthickening_mono
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)) F)
      ⟨0, hU0_fin⟩
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

end SharedHelpers

end

end ConvexGeom
