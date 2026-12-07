/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexVolume
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import ConvexGeom.Affine.JohnPosition
import ConvexGeom.Volume.Centroid
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Beta

/-!
# Simplex Barycentric Integration, Dirichlet Moments, and Quadratic Interpolation Gap

This module develops the general analytic and probabilistic geometry of simplices in arbitrary
dimension:

1. **Uniform barycentric probability measure `stdSimplexProb m`:**
   normalized Lebesgue measure `m! • volume.restrict (solidSimplex m)` on `Fin m → ℝ`, its
   coordinate-permutation invariance, and its affine pushforward onto any nondegenerate simplex in
   any finite-dimensional real normed space, which is the uniform law for every Haar measure.
2. **Dirichlet monomial integral formula:**
   exact Gamma/Beta and factorial evaluations of
   $$\int \prod_{i=0}^m \Lambda_i^{r_i} \, d(\mathrm{stdSimplexProb}\,m)
     = \frac{\Gamma(m + 1) \prod_{i=0}^m \Gamma(1 + r_i)}{\Gamma(m + 1 + \sum_i r_i)},$$
   together with explicit low-order moments of `Λ_i`.
3. **Quadratic interpolation gap and simplex covariance-trace isoperimetry:**
   exact algebraic identities for `W_T(x) = ∑ λ_i ‖v_i‖² - ‖∑ λ_i v_i‖²` (edge-length,
   vertex-distance, and circumsphere forms), its expectation over the standard simplex, and the
   simplex covariance-trace isoperimetric lower bound in terms of simplex volume.

## Main definitions

* `ConvexGeom.baryCoords`: $(m + 1)$ barycentric coordinates `(1 - ∑ y_j, y_0, …, y_{m-1})`.
* `ConvexGeom.stdSimplexProb`: uniform probability measure on `solidSimplex m`.
* `ConvexGeom.simplexBaryMap`: barycentric parametrization `y ↦ ∑ i, baryCoords m y i • v i`.
* `ConvexGeom.simplexQuadGap`: quadratic interpolation gap `∑ w_i ‖v_i‖² - ‖∑ w_i v_i‖²`.

## Main statements

* `ConvexGeom.map_simplexBaryMap_stdSimplexProb`: for an affinely independent `v_0, …, v_m` in an
  `m`-dimensional real normed space and any additive Haar measure `μ`, the pushforward of
  `stdSimplexProb m` under `simplexBaryMap v` is the uniform law `μ(conv v)⁻¹ • μ|_{conv v}`.
* `ConvexGeom.setAverage_convexHull_simplex_eq_integral_stdSimplexProb`: the corresponding
  identity `⨍_{conv v} f dμ = E f(simplexBaryMap v Λ)`, `Λ ∼ stdSimplexProb m`, for any `f`.

## References

* [L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986][devroye1986], §XI.4.1.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexGeom

public section

/-! ### 1. Barycentric Coordinates and Uniform Probability Measure on `solidSimplex m` -/

/-- The `(m + 1)` barycentric coordinates associated to `y : Fin m → ℝ`:
coordinate `0` is `1 - ∑ j, y j`, and coordinate `j.succ` is `y j`. -/
@[expose]
def baryCoords (m : ℕ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (1 - ∑ j : Fin m, y j) y

@[simp]
lemma baryCoords_zero (m : ℕ) (y : Fin m → ℝ) :
    baryCoords m y 0 = 1 - ∑ j : Fin m, y j := rfl

@[simp]
lemma baryCoords_succ (m : ℕ) (y : Fin m → ℝ) (j : Fin m) :
    baryCoords m y j.succ = y j := rfl

lemma sum_baryCoords (m : ℕ) (y : Fin m → ℝ) :
    ∑ i : Fin (m + 1), baryCoords m y i = 1 := by
  simp [baryCoords, Fin.sum_univ_succ]

lemma baryCoords_nonneg_of_mem {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ solidSimplex m) :
    ∀ i : Fin (m + 1), 0 ≤ baryCoords m y i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [baryCoords]; linarith [hy.2]
  · simpa [baryCoords] using hy.1 j

lemma baryCoords_le_one_of_mem {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ solidSimplex m) :
    ∀ i : Fin (m + 1), baryCoords m y i ≤ 1 := by
  intro i
  have hnn := baryCoords_nonneg_of_mem hy
  have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rwa [sum_baryCoords] at hle

lemma continuous_baryCoords (m : ℕ) (i : Fin (m + 1)) :
    Continuous (fun y : Fin m → ℝ => baryCoords m y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)
  · exact continuous_apply j

lemma isClosed_solidSimplex (m : ℕ) : IsClosed (solidSimplex m) := by
  have heq : solidSimplex m =
      (⋂ j : Fin m, {y : Fin m → ℝ | 0 ≤ y j}) ∩ {y : Fin m → ℝ | ∑ j : Fin m, y j ≤ 1} := by
    ext y; simp [solidSimplex]
  rw [heq]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)

lemma isCompact_solidSimplex (m : ℕ) : IsCompact (solidSimplex m) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1))
    (isClosed_solidSimplex m) fun y hy => ⟨hy.1, fun j => ?_⟩
  have := baryCoords_le_one_of_mem hy j.succ
  simpa using this

lemma measurableSet_solidSimplex (m : ℕ) : MeasurableSet (solidSimplex m) :=
  (isClosed_solidSimplex m).measurableSet

/-- The uniform probability measure on `solidSimplex m`:
`m! • volume.restrict (solidSimplex m)`. -/
@[expose]
noncomputable def stdSimplexProb (m : ℕ) : Measure (Fin m → ℝ) :=
  (m.factorial : ℝ≥0∞) • volume.restrict (solidSimplex m)

instance instIsProbabilityMeasure_stdSimplexProb (m : ℕ) :
    IsProbabilityMeasure (stdSimplexProb m) where
  measure_univ := by
    rw [stdSimplexProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_solidSimplex, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), ENNReal.ofReal_one]

lemma stdSimplexProb_ae_mem_solidSimplex (m : ℕ) :
    ∀ᵐ y ∂(stdSimplexProb m), y ∈ solidSimplex m := by
  rw [ae_iff, stdSimplexProb, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_solidSimplex m)]
  have hempty : {y : Fin m → ℝ | y ∉ solidSimplex m} ∩ solidSimplex m = ∅ := by
    ext y; simp
  rw [hempty, measure_empty, mul_zero]

lemma integral_stdSimplexProb_eq_factorial_mul_setIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (f : (Fin m → ℝ) → F) :
    ∫ y, f y ∂(stdSimplexProb m) = (m.factorial : ℝ) • ∫ y in solidSimplex m, f y := by
  rw [stdSimplexProb, integral_smul_measure]
  simp

/-- Any continuous function on `Fin m → ℝ` is integrable under `stdSimplexProb m`. -/
lemma integrable_stdSimplexProb_of_continuous {F : Type*} [NormedAddCommGroup F]
    {m : ℕ} {f : (Fin m → ℝ) → F} (hf : Continuous f) :
    Integrable f (stdSimplexProb m) := by
  rw [stdSimplexProb]
  exact (hf.continuousOn.integrableOn_compact (isCompact_solidSimplex m)).smul_measure
    (ENNReal.natCast_ne_top _)

/-- Barycentric parametrization of a simplex with vertices `v : Fin (m + 1) → E`:
`simplexBaryMap v y = ∑ i, baryCoords m y i • v i`. -/
@[expose]
def simplexBaryMap {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) (y : Fin m → ℝ) : E :=
  ∑ i : Fin (m + 1), baryCoords m y i • v i

lemma simplexBaryMap_eq_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) (y : Fin m → ℝ) :
    simplexBaryMap v y = v 0 + ∑ j : Fin m, y j • (v j.succ - v 0) := by
  unfold simplexBaryMap
  rw [Fin.sum_univ_succ]
  simp only [baryCoords_zero, baryCoords_succ, sub_smul, one_smul, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  abel

lemma continuous_simplexBaryMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) : Continuous (simplexBaryMap v) := by
  unfold simplexBaryMap
  exact continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).smul continuous_const

lemma image_solidSimplex_simplexBaryMap {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin (m + 1) → E) :
    simplexBaryMap v '' solidSimplex m = convexHull ℝ (Set.range v) := by
  rw [convexHull_range_eq_exists_affineCombination]
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Finset.univ, baryCoords m y, fun i _ => baryCoords_nonneg_of_mem hy i,
      sum_baryCoords m y, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_baryCoords m y)]
    rfl
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    classical
    let w' : Fin (m + 1) → ℝ := fun i => if i ∈ s then w i else 0
    have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
      dsimp [w']; split_ifs with hi
      · exact hw0 i hi
      · exact le_rfl
    have hw'1 : ∑ i : Fin (m + 1), w' i = 1 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw1
    let y : Fin m → ℝ := fun j => w' j.succ
    have hy : y ∈ solidSimplex m := by
      refine ⟨fun j => hw'0 j.succ, ?_⟩
      have hsplit : w' 0 + ∑ j : Fin m, y j = 1 := by
        simpa [y, Fin.sum_univ_succ] using hw'1
      linarith [hw'0 0]
    refine ⟨y, hy, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination s v w hw1]
    have hsum_v : ∑ i ∈ s, w i • v i = ∑ i : Fin (m + 1), w' i • v i := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi => by simp [w', hi]
      · intro i _ hi; simp [w', hi]
    rw [hsum_v]
    unfold simplexBaryMap
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun j => rfl) i
    have hsplit : w' 0 + ∑ j : Fin m, y j = 1 := by
      simpa [y, Fin.sum_univ_succ] using hw'1
    have hw0_eq : 1 - ∑ j : Fin m, y j = w' 0 := by linarith
    simp [baryCoords, hw0_eq]

/-- For affinely independent `v_0, …, v_m` in an `m`-dimensional space, `simplexBaryMap v` is a
translate of a continuous linear equivalence `(Fin m → ℝ) ≃L[ℝ] F` (the edge map). -/
private lemma exists_simplexBaryMap_eq_add_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : Module.finrank ℝ F = m) {v : Fin (m + 1) → F} (hv : AffineIndependent ℝ v) :
    ∃ e : (Fin m → ℝ) ≃L[ℝ] F, ∀ y, simplexBaryMap v y = v 0 + e y := by
  let L : (Fin m → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ fun j : Fin m => v j.succ - v 0
  have hli : LinearIndependent ℝ fun j : Fin m => v j.succ - v 0 := by
    have h := ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv).comp
      (finSuccAboveEquiv 0) (finSuccAboveEquiv 0).injective
    convert h using 1
    funext j
    simp [finSuccAboveEquiv_apply]
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hm])).mp hinj
  refine ⟨(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv, fun y => ?_⟩
  rw [simplexBaryMap_eq_vadd]
  change _ = v 0 + L y
  simp [L, Fintype.linearCombination_apply]

/-- **Uniform measure on a simplex**: for affinely independent `v_0, …, v_m` in an `m`-dimensional
real normed space and any additive Haar measure `μ`, the pushforward of `stdSimplexProb m` under
the barycentric map `simplexBaryMap v` is the normalized restriction of `μ` to `conv v`. -/
theorem map_simplexBaryMap_stdSimplexProb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {m : ℕ} (hm : Module.finrank ℝ F = m) {v : Fin (m + 1) → F}
    (hv : AffineIndependent ℝ v) :
    (stdSimplexProb m).map (simplexBaryMap v) =
      (μ (convexHull ℝ (range v)))⁻¹ • μ.restrict (convexHull ℝ (range v)) := by
  obtain ⟨e, he⟩ := exists_simplexBaryMap_eq_add_continuousLinearEquiv hm hv
  let Tm : (Fin m → ℝ) ≃ᵐ F := (e.toHomeomorph.trans (Homeomorph.addLeft (v 0))).toMeasurableEquiv
  have hT : (Tm : (Fin m → ℝ) → F) = simplexBaryMap v := funext fun y => (he y).symm
  -- `Tm` pushes Lebesgue measure to a multiple of `μ`
  have hmap : volume.map Tm = volume.map (e : (Fin m → ℝ) → F) := by
    have hm' : volume.map Tm = (volume.map (e : (Fin m → ℝ) → F)).map (v 0 + ·) := by
      rw [Measure.map_map (measurable_const_add _) e.continuous.measurable]
      rfl
    rw [hm', map_add_left_eq_self]
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, volume.map Tm = c • μ :=
    ⟨_, hmap.trans (Measure.isAddLeftInvariant_eq_smul (volume.map (e : (Fin m → ℝ) → F)) μ)⟩
  have hpre : Tm ⁻¹' convexHull ℝ (range v) = solidSimplex m := by
    rw [← image_solidSimplex_simplexBaryMap, ← hT, Tm.preimage_image]
  have hrestr : (volume.restrict (solidSimplex m)).map Tm =
      c • μ.restrict (convexHull ℝ (range v)) := by
    rw [← hpre, ← Tm.restrict_map, hc, Measure.restrict_smul]
  -- normalization: `m! · c · μ(conv v) = m! · vol(solid) = 1`
  have hone : (m.factorial : ℝ≥0∞) * c * μ (convexHull ℝ (range v)) = 1 := by
    have h1 := (instIsProbabilityMeasure_stdSimplexProb m).measure_univ
    rw [stdSimplexProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hpre,
      ← Tm.map_apply, hc, smul_apply, smul_eq_mul] at h1
    rw [mul_assoc, h1]
  rw [stdSimplexProb, ← hT, Measure.map_smul, hrestr, smul_smul,
    ← ENNReal.eq_inv_of_mul_eq_one_left hone]
  exact Tm.measurable.aemeasurable

/-- **Averages over a simplex**: for affinely independent `v_0, …, v_m` in an `m`-dimensional real
normed space and any additive Haar measure `μ`, the average of any `f` over `conv v` is the
expectation of `f (simplexBaryMap v Λ)` for `Λ ∼ stdSimplexProb m`. -/
theorem setAverage_convexHull_simplex_eq_integral_stdSimplexProb {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure F) [μ.IsAddHaarMeasure]
    {m : ℕ} (hm : Module.finrank ℝ F = m) {v : Fin (m + 1) → F} (hv : AffineIndependent ℝ v)
    (f : F → G) :
    ⨍ x in convexHull ℝ (range v), f x ∂μ = ∫ y, f (simplexBaryMap v y) ∂(stdSimplexProb m) := by
  obtain ⟨e, he⟩ := exists_simplexBaryMap_eq_add_continuousLinearEquiv hm hv
  have hemb : MeasurableEmbedding (simplexBaryMap v) := by
    have hT : simplexBaryMap v =
        (e.toHomeomorph.trans (Homeomorph.addLeft (v 0))).toMeasurableEquiv :=
      funext fun y => he y
    rw [hT]
    exact MeasurableEquiv.measurableEmbedding _
  rw [setAverage_eq', ← map_simplexBaryMap_stdSimplexProb μ hm hv, hemb.integral_map]

/-! ### 2. Coordinate-Permutation Invariance on `stdSimplexProb m` -/

/-- The affine automorphism of `Fin m → ℝ` induced by a permutation `σ` of the `m + 1`
barycentric coordinates. -/
noncomputable def baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ) :=
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun y j => baryCoords m y (σ j.succ)
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun y j => baryCoords m y (σ.symm j.succ)
  have hbary_comp : ∀ (τ : Equiv.Perm (Fin (m + 1))) (y : Fin m → ℝ) (i : Fin (m + 1)),
      baryCoords m (fun j => baryCoords m y (τ j.succ)) i = baryCoords m y (τ i) := by
    intro τ y i
    refine Fin.cases ?_ (fun j => rfl) i
    have hsum : ∑ k : Fin (m + 1), baryCoords m y (τ k) = 1 := by
      rw [Equiv.sum_comp τ (baryCoords m y), sum_baryCoords]
    rw [Fin.sum_univ_succ] at hsum
    simp only [baryCoords_zero]
    linarith
  have hlin_f : ∀ y z : Fin m → ℝ, f (z + y) =
      (fun j => baryCoords m z (σ j.succ) - baryCoords m 0 (σ j.succ)) + f y := by
    intro y z
    ext j
    simp only [f, Pi.add_apply]
    have hcase : ∀ i : Fin (m + 1),
        baryCoords m (z + y) i = baryCoords m z i - baryCoords m 0 i + baryCoords m y i := by
      intro i
      refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
      simp only [baryCoords_zero, Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero]
      ring
    exact hcase (σ j.succ)
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z j => baryCoords m z (σ j.succ) - baryCoords m 0 (σ j.succ)
      map_add' := fun x y => by
        ext j
        have hcase : ∀ i : Fin (m + 1),
            baryCoords m (x + y) i - baryCoords m 0 i =
              (baryCoords m x i - baryCoords m 0 i) + (baryCoords m y i - baryCoords m 0 i) := by
          intro i
          refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
          simp only [baryCoords_zero, Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply,
            Finset.sum_const_zero, sub_zero]
          ring
        exact hcase (σ j.succ)
      map_smul' := fun c x => by
        ext j
        have hcase : ∀ i : Fin (m + 1),
            baryCoords m (c • x) i - baryCoords m 0 i =
              c * (baryCoords m x i - baryCoords m 0 i) := by
          intro i
          refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
          simp only [baryCoords_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            Pi.zero_apply, Finset.sum_const_zero, sub_zero]
          ring
        exact hcase (σ j.succ) }
  let L_inv : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z j => baryCoords m z (σ.symm j.succ) - baryCoords m 0 (σ.symm j.succ)
      map_add' := fun x y => by
        ext j
        have hcase : ∀ i : Fin (m + 1),
            baryCoords m (x + y) i - baryCoords m 0 i =
              (baryCoords m x i - baryCoords m 0 i) + (baryCoords m y i - baryCoords m 0 i) := by
          intro i
          refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
          simp only [baryCoords_zero, Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply,
            Finset.sum_const_zero, sub_zero]
          ring
        exact hcase (σ.symm j.succ)
      map_smul' := fun c x => by
        ext j
        have hcase : ∀ i : Fin (m + 1),
            baryCoords m (c • x) i - baryCoords m 0 i =
              c * (baryCoords m x i - baryCoords m 0 i) := by
          intro i
          refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
          simp only [baryCoords_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            Pi.zero_apply, Finset.sum_const_zero, sub_zero]
          ring
        exact hcase (σ.symm j.succ) }
  have hfg : ∀ y, f (g y) = y := fun y => by
    ext j
    change baryCoords m (fun k => baryCoords m y (σ.symm k.succ)) (σ j.succ) = y j
    rw [hbary_comp σ.symm y (σ j.succ), Equiv.symm_apply_apply]
    rfl
  have hgf : ∀ y, g (f y) = y := fun y => by
    ext j
    change baryCoords m (fun k => baryCoords m y (σ k.succ)) (σ.symm j.succ) = y j
    rw [hbary_comp σ y (σ.symm j.succ), Equiv.apply_symm_apply]
    rfl
  have hlin_gf : ∀ z, L_inv (L z) = z := fun z => by
    have h1 : f (z + 0) = L z + f 0 := hlin_f 0 z
    have h2 : g (L z + f 0) = L_inv (L z) + g (f 0) := by
      ext j
      simp only [g, L_inv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      have hcase : ∀ i : Fin (m + 1),
          baryCoords m (L z + f 0) i =
            baryCoords m (L z) i - baryCoords m 0 i + baryCoords m (f 0) i := by
        intro i
        refine Fin.cases ?_ (fun k => by simp [baryCoords]) i
        simp only [baryCoords_zero, Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply,
          Finset.sum_const_zero, sub_zero]
        ring
      exact hcase (σ.symm j.succ)
    rw [add_zero] at h1
    rw [← h1, hgf z, hgf 0, add_zero] at h2
    exact h2.symm
  have hlin_fg : ∀ z, L (L_inv z) = z := fun z => by
    have h1 : g (z + 0) = L_inv z + g 0 := by
      ext j
      simp only [g, L_inv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      have hcase : ∀ i : Fin (m + 1),
          baryCoords m (z + 0) i =
            baryCoords m z i - baryCoords m 0 i + baryCoords m 0 i := by
        intro i; simp
      exact hcase (σ.symm j.succ)
    have h2 := hlin_f (g 0) (L_inv z)
    rw [add_zero] at h1
    rw [← h1, hfg z, hfg 0, add_zero] at h2
    exact h2.symm
  { toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    linear := LinearEquiv.ofLinearMap L L_inv (LinearMap.ext hlin_fg) (LinearMap.ext hlin_gf)
    map_vadd' := fun y z => by
      change f (z + y) = L z + f y
      exact hlin_f y z }

@[simp]
lemma baryCoords_baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (y : Fin m → ℝ)
    (i : Fin (m + 1)) :
    baryCoords m (baryPerm m σ y) i = baryCoords m y (σ i) := by
  refine Fin.cases ?_ (fun j => rfl) i
  have hsum : ∑ k : Fin (m + 1), baryCoords m y (σ k) = 1 := by
    rw [Equiv.sum_comp σ (baryCoords m y), sum_baryCoords]
  rw [Fin.sum_univ_succ] at hsum
  simp only [baryCoords_zero]
  change 1 - ∑ j : Fin m, baryCoords m y (σ j.succ) = baryCoords m y (σ 0)
  linarith

lemma baryPerm_maps_solidSimplex (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    baryPerm m σ '' solidSimplex m = solidSimplex m := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h := baryCoords_nonneg_of_mem hy (σ j.succ)
      change 0 ≤ baryCoords m y (σ j.succ)
      exact h
    · have h0 := baryCoords_nonneg_of_mem hy (σ 0)
      have hsum := sum_baryCoords m (baryPerm m σ y)
      rw [Fin.sum_univ_succ, baryCoords_baryPerm] at hsum
      have hsucc : ∑ j : Fin m, baryCoords m (baryPerm m σ y) j.succ =
          ∑ j : Fin m, (baryPerm m σ y) j := rfl
      linarith
  · intro hx
    refine ⟨(baryPerm m σ).symm x, ?_, (baryPerm m σ).apply_symm_apply x⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h := baryCoords_nonneg_of_mem hx (σ.symm j.succ)
      change 0 ≤ baryCoords m x (σ.symm j.succ)
      exact h
    · have h0 := baryCoords_nonneg_of_mem hx (σ.symm 0)
      have hsum : ∑ k : Fin (m + 1), baryCoords m x (σ.symm k) = 1 := by
        rw [Equiv.sum_comp σ.symm (baryCoords m x), sum_baryCoords]
      rw [Fin.sum_univ_succ] at hsum
      change (∑ j : Fin m, baryCoords m x (σ.symm j.succ)) ≤ 1
      linarith

/-- **Coordinate-Permutation Invariance of `stdSimplexProb m`:**
every permutation of the `m + 1` barycentric coordinates preserves `stdSimplexProb m`. -/
theorem measurePreserving_baryPerm_stdSimplexProb (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (baryPerm m σ) (stdSimplexProb m) (stdSimplexProb m) := by
  let A := baryPerm m σ
  have hA_cont : Continuous A := by
    have hfun : (A : (Fin m → ℝ) → (Fin m → ℝ)) = fun y j => baryCoords m y (σ j.succ) := rfl
    rw [hfun]
    exact continuous_pi fun j => continuous_baryCoords m (σ j.succ)
  -- Determine `|det A.linear| = 1` from `A '' solidSimplex m = solidSimplex m`.
  have himg_vol : ∀ s : Set (Fin m → ℝ),
      volume (A '' s) = ENNReal.ofReal |LinearMap.det (A.linear : (Fin m → ℝ) →ₗ[ℝ] _)| *
        volume s := fun s => by
    have hdecomp : A '' s = (fun z => A 0 + z) '' (A.linear '' s) := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨A.linear y, ⟨y, hy, rfl⟩, ?_⟩
        have h := A.map_vadd (0 : Fin m → ℝ) y
        simpa [vadd_eq_add, add_comm] using h.symm
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        have h := A.map_vadd (0 : Fin m → ℝ) y
        simpa [vadd_eq_add, add_comm] using h
    rw [hdecomp]
    have htrans : (fun z => A 0 + z) '' (A.linear '' s) =
        (fun z => -A 0 + z) ⁻¹' (A.linear '' s) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz]; simpa using hw,
        fun hz => ⟨-A 0 + z, hz, by abel⟩⟩
    rw [htrans, measure_preimage_add]
    exact Measure.addHaar_image_linearMap volume (A.linear : (Fin m → ℝ) →ₗ[ℝ] _) s
  have hdet_one : ENNReal.ofReal |LinearMap.det (A.linear : (Fin m → ℝ) →ₗ[ℝ] _)| = 1 := by
    have h := himg_vol (solidSimplex m)
    rw [baryPerm_maps_solidSimplex, volume_solidSimplex] at h
    have hpos : (0 : ℝ) < 1 / (m.factorial : ℝ) :=
      div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hne0 : ENNReal.ofReal (1 / (m.factorial : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpos).ne'
    have htop : ENNReal.ofReal (1 / (m.factorial : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := congrArg (· * (ENNReal.ofReal (1 / (m.factorial : ℝ)))⁻¹) h
    simp only [mul_assoc, ENNReal.mul_inv_cancel hne0 htop, mul_one] at hmul
    exact hmul.symm
  have hpre_vol : ∀ s : Set (Fin m → ℝ), volume (A ⁻¹' s) = volume s := fun s => by
    have h := himg_vol (A ⁻¹' s)
    rw [A.surjective.image_preimage, hdet_one, one_mul] at h
    exact h.symm
  refine ⟨hA_cont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hA_cont.measurable hs, stdSimplexProb, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hA_cont.measurable hs), Measure.restrict_apply hs]
  congr 1
  have hpre_inter : A ⁻¹' s ∩ solidSimplex m = A ⁻¹' (s ∩ solidSimplex m) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hys, hy⟩
      exact ⟨hys, baryPerm_maps_solidSimplex m σ ▸ ⟨y, hy, rfl⟩⟩
    · rintro ⟨hys, hAy⟩
      rw [← baryPerm_maps_solidSimplex m σ] at hAy
      rcases hAy with ⟨z, hz, hzy⟩
      have hzeq : z = y := A.injective hzy
      exact ⟨hys, hzeq ▸ hz⟩
  rw [hpre_inter, hpre_vol]

/-! ### 3. Dirichlet Monomial Integral Formula -/

/-- Beta integral on `(0, 1)` in `ℝ≥0∞` via Mathlib's `ProbabilityTheory.lintegral_betaPDF_eq_one`.
-/
lemma lintegral_Ioo_rpow_mul_one_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have hb_pos : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  have hfactor :
      ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
        ENNReal.ofReal (1 / ProbabilityTheory.beta α β * t ^ (α - 1) * (1 - t) ^ (β - 1)) =
          ENNReal.ofReal (1 / ProbabilityTheory.beta α β) *
            ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) := fun t _ => by
    rw [mul_assoc, ENNReal.ofReal_mul (one_div_nonneg.mpr hb_pos.le)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hfactor,
    lintegral_const_mul _ (by fun_prop)] at h1
  have hmul := congrArg (ENNReal.ofReal (ProbabilityTheory.beta α β) * ·) h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul hb_pos.le, mul_one_div_cancel hb_pos.ne',
    ENNReal.ofReal_one, one_mul, mul_one] at hmul
  exact hmul

/-- **Dirichlet Monomial Integral on `solidSimplex m` (`ℝ≥0∞` form):**
for all exponents `r : Fin (m + 1) → ℝ` with `∀ i, -1 < r i`:
$$\int_{y \in \mathrm{solidSimplex}\,m} \prod_{i=0}^m \Lambda_i(y)^{r_i} \, dy
  = \frac{\prod_{i=0}^m \Gamma(1 + r_i)}{\Gamma(m + 1 + \sum_{i=0}^m r_i)}.$$ -/
theorem lintegral_solidSimplex_prod_baryCoords_rpow : ∀ (m : ℕ) (r : Fin (m + 1) → ℝ),
    (∀ i, -1 < r i) →
    ∫⁻ y in solidSimplex m, ENNReal.ofReal (∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i)) =
      ENNReal.ofReal ((∏ i : Fin (m + 1), Real.Gamma (1 + r i)) /
        Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r i))
  | 0, r, hr => by
    have hsolid : solidSimplex 0 = univ := by ext y; simp [solidSimplex]
    have hvol : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [← hsolid, volume_solidSimplex]; simp
    have hGpos : 0 < Real.Gamma (1 + r 0) := Real.Gamma_pos_of_pos (by linarith [hr 0])
    have hprod : ∀ y : Fin 0 → ℝ,
        ∏ i : Fin 1, (baryCoords 0 y i) ^ (r i) = 1 := fun y => by
      simp [baryCoords]
    simp_rw [hsolid, hprod]
    rw [Measure.restrict_univ, ENNReal.ofReal_one, lintegral_const, hvol, one_mul,
      Fin.prod_univ_one, Fin.sum_univ_one, Nat.cast_zero, zero_add, div_self hGpos.ne',
      ENNReal.ofReal_one]
  | m + 1, r, hr => by
    -- Split `Fin (m + 1) → ℝ` into `ℝ × (Fin m → ℝ)` via `piFinSuccAbove _ 0`.
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
      (solidSimplex (m + 1)).indicator fun y =>
        ENNReal.ofReal (∏ i : Fin (m + 2), (baryCoords (m + 1) y i) ^ (r i))
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ (measurableSet_solidSimplex (m + 1))
      refine ENNReal.measurable_ofReal.comp ?_
      exact Finset.measurable_fun_prod _ fun i _ =>
        (continuous_baryCoords (m + 1) i).measurable.pow_const (r i)
    rw [← lintegral_indicator (measurableSet_solidSimplex (m + 1))]
    change ∫⁻ y, F y = _
    have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding (fun p => F (e.symm p))
    have hleft : ∫⁻ y, F y = ∫⁻ p : ℝ × (Fin m → ℝ), F (e.symm p) := by
      rw [← hcomp]
      refine lintegral_congr fun y => ?_
      change F y = F (e.symm (e y))
      rw [e.symm_apply_apply]
    rw [hleft, Measure.volume_eq_prod]
    rw [lintegral_prod (fun p => F (e.symm p)) (hF_meas.comp e.symm.measurable).aemeasurable]
    -- Restrict the outer integral from `ℝ` to `Ioo 0 1` (endpoints `{0, 1}` are null).
    have hzero_out : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 →
        t ≠ 0 → t ≠ 1 → ∫⁻ z : Fin m → ℝ, F (e.symm (t, z)) = 0 := by
      intro t ht ht0 ht1
      refine lintegral_eq_zero_iff (hF_meas.comp (e.symm.measurable.comp
        (measurable_const.prodMk measurable_id))) |>.mpr (ae_of_all _ fun z => ?_)
      have hnot : e.symm (t, z) ∉ solidSimplex (m + 1) := by
        intro hmem
        have ht_ge : 0 ≤ t := by
          have := hmem.1 0
          simpa [e] using this
        have ht_le : t ≤ 1 := by
          have h1 := baryCoords_le_one_of_mem hmem (Fin.succ 0)
          simpa [e, baryCoords] using h1
        exact ht ⟨lt_of_le_of_ne ht_ge ht0.symm, lt_of_le_of_ne ht_le ht1⟩
      simp [F, hnot]
    have hsplit_t :
        ∫⁻ t : ℝ, ∫⁻ z : Fin m → ℝ, F (e.symm (t, z)) =
          ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z : Fin m → ℝ, F (e.symm (t, z)) := by
      rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      have hcompl_zero : ∫⁻ t in (Ioo (0 : ℝ) 1)ᶜ, ∫⁻ z : Fin m → ℝ, F (e.symm (t, z)) = 0 := by
        refine setLIntegral_eq_zero_iff (measurableSet_Ioo.compl) ?_ |>.mpr ?_
        · exact (hF_meas.comp e.symm.measurable).lintegral_prod_right'
        · have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
            Set.Finite.measure_zero (Set.toFinite _) volume
          filter_upwards [compl_mem_ae_iff.mpr hnull] with t hne ht
          have ht0 : t ≠ 0 := fun h => hne (by simp [h])
          have ht1 : t ≠ 1 := fun h => hne (by simp [h])
          exact hzero_out t ht ht0 ht1
      rw [hcompl_zero, add_zero]
    rw [hsplit_t]
    -- Define the reduced exponent tuple `r' : Fin (m + 1) → ℝ` dropping `1 = Fin.succ 0`.
    let r' : Fin (m + 1) → ℝ := Fin.cons (r 0) (fun j : Fin m => r j.succ.succ)
    have hr' : ∀ i : Fin (m + 1), -1 < r' i := fun i =>
      Fin.cases (hr 0) (fun j => hr j.succ.succ) i
    have hr_sum_split : ∑ i : Fin (m + 2), r i = r (Fin.succ 0) + ∑ i : Fin (m + 1), r' i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [r', Fin.cons_zero, Fin.cons_succ]
      ring
    have hr_prod_split :
        ∏ i : Fin (m + 2), Real.Gamma (1 + r i) =
          Real.Gamma (1 + r (Fin.succ 0)) * ∏ i : Fin (m + 1), Real.Gamma (1 + r' i) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [r', Fin.cons_zero, Fin.cons_succ]
      ring
    -- Evaluate the inner integral over `z : Fin m → ℝ` for fixed `t ∈ (0, 1)` by scaling
    -- `z = (1 - t) • w`.
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ z : Fin m → ℝ, F (e.symm (t, z)) =
          ENNReal.ofReal (t ^ r (Fin.succ 0) * (1 - t) ^ ((m : ℝ) + ∑ i : Fin (m + 1), r' i)) *
            ENNReal.ofReal ((∏ i : Fin (m + 1), Real.Gamma (1 + r' i)) /
              Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i)) := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      let S : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
        LinearEquiv.smulOfNeZero ℝ (Fin m → ℝ) (1 - t) h1t.ne'
      have hS_meas : Measurable (S : (Fin m → ℝ) → (Fin m → ℝ)) :=
        S.toContinuousLinearEquiv.continuous.measurable
      have hS_mp : MeasurePreserving S (ENNReal.ofReal ((1 - t) ^ m) • volume) volume := by
        refine ⟨hS_meas, ?_⟩
        ext A hA
        rw [Measure.map_apply hS_meas hA, smul_apply, smul_eq_mul]
        have hpre : S ⁻¹' A = (1 - t)⁻¹ • A := by
          ext w
          simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h1t.ne'),
            inv_inv]
          rfl
        rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr h1t.le)]
        simp only [Module.finrank_pi, Fintype.card_fin]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg h1t.le m), ← mul_pow,
          mul_inv_cancel₀ h1t.ne', one_pow, ENNReal.ofReal_one, one_mul]
      have hsub := hS_mp.lintegral_comp_emb
        S.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
        (fun z => F (e.symm (t, z)))
      rw [← hsub, lintegral_smul_measure, smul_eq_mul]
      have hmem_iff : ∀ w : Fin m → ℝ,
          e.symm (t, S w) ∈ solidSimplex (m + 1) ↔ w ∈ solidSimplex m := by
        intro w
        have h0 : e.symm (t, S w) 0 = t := by simp [e]
        have hsucc : ∀ j : Fin m, e.symm (t, S w) j.succ = (1 - t) * w j := fun j => by
          simp [e, S]
        constructor
        · rintro ⟨hnn, hsum⟩
          refine ⟨fun j => ?_, ?_⟩
          · have := hnn j.succ
            rw [hsucc j] at this
            exact nonneg_of_mul_nonneg_right this h1t
          · rw [Fin.sum_univ_succ, h0] at hsum
            simp_rw [hsucc, ← Finset.mul_sum] at hsum
            nlinarith
        · rintro ⟨hnn, hsum⟩
          refine ⟨fun i => Fin.cases (by rw [h0]; exact ht0.le)
            (fun j => by rw [hsucc j]; exact mul_nonneg h1t.le (hnn j)) i, ?_⟩
          rw [Fin.sum_univ_succ, h0]
          simp_rw [hsucc, ← Finset.mul_sum]
          nlinarith
      have hpt : ∀ w : Fin m → ℝ,
          F (e.symm (t, S w)) =
            ENNReal.ofReal (t ^ r (Fin.succ 0) * (1 - t) ^ (∑ i : Fin (m + 1), r' i)) *
              (solidSimplex m).indicator
                (fun w => ENNReal.ofReal (∏ i : Fin (m + 1), (baryCoords m w i) ^ r' i)) w := by
        intro w
        by_cases hw : w ∈ solidSimplex m
        · have hw' : e.symm (t, S w) ∈ solidSimplex (m + 1) := (hmem_iff w).mpr hw
          simp only [F, indicator_of_mem hw', indicator_of_mem hw]
          have h0 : e.symm (t, S w) 0 = t := by simp [e]
          have hsucc : ∀ j : Fin m, e.symm (t, S w) j.succ = (1 - t) * w j := fun j => by
            simp [e, S]
          have hb0 : baryCoords (m + 1) (e.symm (t, S w)) 0 = (1 - t) * baryCoords m w 0 := by
            simp only [baryCoords_zero, Fin.sum_univ_succ, h0, hsucc, ← Finset.mul_sum]
            ring
          have hb1 : baryCoords (m + 1) (e.symm (t, S w)) (Fin.succ 0) = t := by
            simpa [baryCoords] using h0
          have hbs : ∀ j : Fin m,
              baryCoords (m + 1) (e.symm (t, S w)) j.succ.succ = (1 - t) * baryCoords m w j.succ :=
            fun j => by simpa [baryCoords] using hsucc j
          have hprod_eq :
              ∏ i : Fin (m + 2), (baryCoords (m + 1) (e.symm (t, S w)) i) ^ r i =
                (t ^ r (Fin.succ 0) * (1 - t) ^ (∑ i : Fin (m + 1), r' i)) *
                  ∏ i : Fin (m + 1), (baryCoords m w i) ^ r' i := by
            have hnn_b : ∀ i : Fin (m + 1), 0 ≤ baryCoords m w i := baryCoords_nonneg_of_mem hw
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hb0, hb1]
            simp_rw [hbs]
            rw [Real.mul_rpow h1t.le (hnn_b 0)]
            have hprod_s :
                ∏ j : Fin m, ((1 - t) * baryCoords m w j.succ) ^ r j.succ.succ =
                  (∏ j : Fin m, (1 - t) ^ r j.succ.succ) *
                    ∏ j : Fin m, (baryCoords m w j.succ) ^ r j.succ.succ := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => Real.mul_rpow h1t.le (hnn_b j.succ)
            rw [hprod_s]
            have hpow_1t :
                (1 - t) ^ r 0 * ∏ j : Fin m, (1 - t) ^ r j.succ.succ =
                  (1 - t) ^ (∑ i : Fin (m + 1), r' i) := by
              rw [Fin.sum_univ_succ, Real.rpow_add h1t, Real.rpow_sum_of_pos h1t]
              rfl
            have hprod_r' :
                (baryCoords m w 0) ^ r 0 * ∏ j : Fin m, (baryCoords m w j.succ) ^ r j.succ.succ =
                  ∏ i : Fin (m + 1), (baryCoords m w i) ^ r' i := by
              rw [Fin.prod_univ_succ]
              rfl
            calc
              (1 - t) ^ r 0 * baryCoords m w 0 ^ r 0 *
                  (t ^ r (Fin.succ 0) *
                    ((∏ j : Fin m, (1 - t) ^ r j.succ.succ) *
                      ∏ j : Fin m, baryCoords m w j.succ ^ r j.succ.succ))
                = (t ^ r (Fin.succ 0) * ((1 - t) ^ r 0 * ∏ j : Fin m, (1 - t) ^ r j.succ.succ)) *
                    (baryCoords m w 0 ^ r 0 *
                      ∏ j : Fin m, baryCoords m w j.succ ^ r j.succ.succ) := by ring
              _ = _ := by rw [hpow_1t, hprod_r']
          rw [hprod_eq, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _)
            (Real.rpow_nonneg h1t.le _))]
        · have hw' : e.symm (t, S w) ∉ solidSimplex (m + 1) := mt (hmem_iff w).mp hw
          simp [F, hw', hw]
      simp_rw [hpt]
      have hmeas_ind : Measurable ((solidSimplex m).indicator fun w : Fin m → ℝ =>
          ENNReal.ofReal (∏ i : Fin (m + 1), (baryCoords m w i) ^ r' i)) := by
        refine Measurable.indicator ?_ (measurableSet_solidSimplex m)
        exact ENNReal.measurable_ofReal.comp
          (Finset.measurable_fun_prod _ fun i _ =>
            (continuous_baryCoords m i).measurable.pow_const (r' i))
      rw [lintegral_const_mul _ hmeas_ind, lintegral_indicator (measurableSet_solidSimplex m),
        lintegral_solidSimplex_prod_baryCoords_rpow m r' hr', ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg h1t.le m)]
      congr 2
      rw [← Real.rpow_natCast (1 - t) m,
        show (1 - t) ^ (m : ℝ) * (t ^ r (Fin.succ 0) * (1 - t) ^ (∑ i : Fin (m + 1), r' i)) =
          t ^ r (Fin.succ 0) * ((1 - t) ^ (m : ℝ) * (1 - t) ^ (∑ i : Fin (m + 1), r' i)) by ring,
        ← Real.rpow_add h1t]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      lintegral_mul_const _ (by fun_prop)]
    have hα : 0 < 1 + r (Fin.succ 0) := by linarith [hr (Fin.succ 0)]
    have hβ : 0 < (m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i := by
      have hsum_gt : -((m + 1 : ℕ) : ℝ) < ∑ i : Fin (m + 1), r' i := by
        have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (m + 1)))
          (fun i _ => hr' i)
        simpa using h
      push_cast at hsum_gt
      linarith
    have hbeta := lintegral_Ioo_rpow_mul_one_sub_rpow hα hβ
    have hexp_eq :
        ∀ t ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ r (Fin.succ 0) * (1 - t) ^ ((m : ℝ) + ∑ i : Fin (m + 1), r' i)) =
            ENNReal.ofReal (t ^ (1 + r (Fin.succ 0) - 1) *
              (1 - t) ^ ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i - 1)) := fun t _ => by
      congr 1; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioo hexp_eq, hbeta]
    have hpos1 : 0 ≤ Real.Gamma (1 + r (Fin.succ 0)) *
        Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i) /
        Real.Gamma (1 + r (Fin.succ 0) + ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i)) :=
      div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hα).le (Real.Gamma_pos_of_pos hβ).le)
        (Real.Gamma_pos_of_pos (add_pos hα hβ)).le
    rw [← ENNReal.ofReal_mul hpos1]
    congr 1
    have hGβ_ne : Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i) ≠ 0 :=
      (Real.Gamma_pos_of_pos hβ).ne'
    have hdenom_eq :
        1 + r (Fin.succ 0) + ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r' i) =
          ((m + 1 : ℕ) : ℝ) + 1 + ∑ i : Fin (m + 2), r i := by
      rw [hr_sum_split]; push_cast; ring
    rw [hdenom_eq, hr_prod_split]
    field_simp [hGβ_ne]

/-- **Dirichlet Monomial Expectation Formula (Real Exponents):**
for all `r : Fin (m + 1) → ℝ` with `∀ i, 0 ≤ r i`,
$$\int \prod_{i=0}^m \Lambda_i^{r_i} \, d(\mathrm{stdSimplexProb}\,m)
  = \frac{\Gamma(m + 1) \prod_{i=0}^m \Gamma(1 + r_i)}{\Gamma(m + 1 + \sum_{i=0}^m r_i)}.$$ -/
theorem integral_prod_baryCoords_rpow_stdSimplexProb (m : ℕ) (r : Fin (m + 1) → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    ∫ y, (∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i)) ∂(stdSimplexProb m) =
      Real.Gamma ((m : ℝ) + 1) * (∏ i : Fin (m + 1), Real.Gamma (1 + r i)) /
        Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r i) := by
  have hcont : Continuous (fun y : Fin m → ℝ =>
      ∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i)) := by
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_baryCoords m i).rpow_const fun y => Or.inr (hr i)
  have hint : IntegrableOn (fun y : Fin m → ℝ =>
      ∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i)) (solidSimplex m) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_solidSimplex m)
  have hnn : 0 ≤ᵐ[volume.restrict (solidSimplex m)] fun y : Fin m → ℝ =>
      ∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i) :=
    ae_restrict_of_forall_mem (measurableSet_solidSimplex m) fun y hy =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (baryCoords_nonneg_of_mem hy i) _
  have hlin := lintegral_solidSimplex_prod_baryCoords_rpow m r (fun i => by linarith [hr i])
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hlin
  have hreal := congrArg ENNReal.toReal hlin
  have hpos_rhs : 0 ≤ (∏ i : Fin (m + 1), Real.Gamma (1 + r i)) /
      Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), r i) :=
    div_nonneg (Finset.prod_nonneg fun i _ => (Real.Gamma_pos_of_pos (by linarith [hr i])).le)
      (Real.Gamma_pos_of_pos (by
        have hsum : 0 ≤ ∑ i : Fin (m + 1), r i := Finset.sum_nonneg fun i _ => hr i
        linarith [Nat.cast_nonneg (α := ℝ) m])).le
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_solidSimplex m) fun y hy =>
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg (baryCoords_nonneg_of_mem hy i) _),
      ENNReal.toReal_ofReal hpos_rhs] at hreal
  rw [integral_stdSimplexProb_eq_factorial_mul_setIntegral, smul_eq_mul, hreal,
    Real.Gamma_nat_eq_factorial, mul_div_assoc]

/-- **Dirichlet Monomial Expectation Formula (Natural Exponents):**
for all `r : Fin (m + 1) → ℕ`:
$$\int \prod_{i=0}^m \Lambda_i^{r_i} \, d(\mathrm{stdSimplexProb}\,m)
  = \frac{m! \prod_{i=0}^m (r_i)!}{(m + \sum_{i=0}^m r_i)!}.$$ -/
theorem integral_prod_baryCoords_pow_stdSimplexProb (m : ℕ) (r : Fin (m + 1) → ℕ) :
    ∫ y, (∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i)) ∂(stdSimplexProb m) =
      ((m.factorial : ℝ) * ∏ i : Fin (m + 1), ((r i).factorial : ℝ)) /
        (((m + ∑ i : Fin (m + 1), r i).factorial : ℝ)) := by
  have h := integral_prod_baryCoords_rpow_stdSimplexProb m (fun i => (r i : ℝ))
    (fun i => Nat.cast_nonneg _)
  have hpt : ∀ y : Fin m → ℝ,
      ∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i : ℝ) =
        ∏ i : Fin (m + 1), (baryCoords m y i) ^ (r i) := fun y =>
    Finset.prod_congr rfl fun i _ => Real.rpow_natCast _ _
  simp_rw [hpt] at h
  rw [h, Real.Gamma_nat_eq_factorial]
  have hprod : ∏ i : Fin (m + 1), Real.Gamma (1 + (r i : ℝ)) =
      ∏ i : Fin (m + 1), ((r i).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hden : Real.Gamma ((m : ℝ) + 1 + ∑ i : Fin (m + 1), (r i : ℝ)) =
      (((m + ∑ i : Fin (m + 1), r i).factorial : ℝ)) := by
    have heq : (m : ℝ) + 1 + ∑ i : Fin (m + 1), (r i : ℝ) =
        ((m + ∑ i : Fin (m + 1), r i : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  rw [hprod, hden]

/-- First moment of a barycentric coordinate: `E[Λ_i] = 1 / (m + 1)`. -/
theorem integral_baryCoords_stdSimplexProb (m : ℕ) (i : Fin (m + 1)) :
    ∫ y, baryCoords m y i ∂(stdSimplexProb m) = 1 / ((m : ℝ) + 1) := by
  classical
  have h := integral_prod_baryCoords_pow_stdSimplexProb m (fun k => if k = i then 1 else 0)
  have hpt : ∀ y : Fin m → ℝ,
      ∏ k : Fin (m + 1), (baryCoords m y k) ^ (if k = i then 1 else 0) = baryCoords m y i := by
    intro y
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hpt] at h
  rw [h]
  have hsum : ∑ k : Fin (m + 1), (if k = i then 1 else 0) = 1 := by simp
  have hprod : ∏ k : Fin (m + 1), (((if k = i then 1 else 0 : ℕ).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun k _ => by split_ifs <;> simp
  rw [hsum, hprod, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hne]

/-- Second moment of a single barycentric coordinate: `E[Λ_i²] = 2 / ((m + 1)(m + 2))`. -/
theorem integral_baryCoords_sq_stdSimplexProb (m : ℕ) (i : Fin (m + 1)) :
    ∫ y, (baryCoords m y i) ^ 2 ∂(stdSimplexProb m) =
      2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  classical
  have h := integral_prod_baryCoords_pow_stdSimplexProb m (fun k => if k = i then 2 else 0)
  have hpt : ∀ y : Fin m → ℝ,
      ∏ k : Fin (m + 1), (baryCoords m y k) ^ (if k = i then 2 else 0) =
        (baryCoords m y i) ^ 2 := by
    intro y
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hpt] at h
  rw [h]
  have hsum : ∑ k : Fin (m + 1), (if k = i then 2 else 0) = 2 := by simp
  have hprod : ∏ k : Fin (m + 1), (((if k = i then 2 else 0 : ℕ).factorial : ℝ)) = 2 := by
    rw [Finset.prod_eq_single i]
    · simp [Nat.factorial_two]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hprod, show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hne]
  ring

/-- Off-diagonal second moment: for `i ≠ j`, `E[Λ_i Λ_j] = 1 / ((m + 1)(m + 2))`. -/
theorem integral_baryCoords_mul_baryCoords_stdSimplexProb (m : ℕ) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∫ y, baryCoords m y i * baryCoords m y j ∂(stdSimplexProb m) =
      1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  classical
  let r : Fin (m + 1) → ℕ := fun k => if k = i ∨ k = j then 1 else 0
  have h := integral_prod_baryCoords_pow_stdSimplexProb m r
  have hpt : ∀ y : Fin m → ℝ,
      ∏ k : Fin (m + 1), (baryCoords m y k) ^ (r k) = baryCoords m y i * baryCoords m y j := by
    intro y
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
    · rw [Finset.prod_pair hij]
      simp [r]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [r, hk.1, hk.2]
  simp_rw [hpt] at h
  rw [h]
  have hsum : ∑ k : Fin (m + 1), r k = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
    · rw [Finset.sum_pair hij]; simp [r]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [r, hk.1, hk.2]
  have hprod : ∏ k : Fin (m + 1), ((r k).factorial : ℝ) = 1 := by
    refine Finset.prod_eq_one fun k _ => by dsimp [r]; split_ifs <;> simp
  rw [hsum, hprod, mul_one, show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hne]
  ring

/-- Fourth moment of a barycentric coordinate:
`E[Λ_i⁴] = 24 / ((m + 1)(m + 2)(m + 3)(m + 4))`. -/
theorem integral_baryCoords_pow_four_stdSimplexProb (m : ℕ) (i : Fin (m + 1)) :
    ∫ y, (baryCoords m y i) ^ 4 ∂(stdSimplexProb m) =
      24 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  classical
  have h := integral_prod_baryCoords_pow_stdSimplexProb m (fun k => if k = i then 4 else 0)
  have hpt : ∀ y : Fin m → ℝ,
      ∏ k : Fin (m + 1), (baryCoords m y k) ^ (if k = i then 4 else 0) =
        (baryCoords m y i) ^ 4 := by
    intro y
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hpt] at h
  rw [h]
  have hsum : ∑ k : Fin (m + 1), (if k = i then 4 else 0) = 4 := by simp
  have hprod : ∏ k : Fin (m + 1), (((if k = i then 4 else 0 : ℕ).factorial : ℝ)) = 24 := by
    rw [Finset.prod_eq_single i]
    · norm_num [Nat.factorial]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hprod,
    show m + 4 = (m + 3) + 1 by omega, Nat.factorial_succ,
    show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ,
    show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hne]
  ring

/-- Off-diagonal fourth moment: for `i ≠ j`,
`E[Λ_i² Λ_j²] = 4 / ((m + 1)(m + 2)(m + 3)(m + 4))`. -/
theorem integral_baryCoords_sq_mul_sq_stdSimplexProb (m : ℕ) {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    ∫ y, (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2 ∂(stdSimplexProb m) =
      4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  classical
  let r : Fin (m + 1) → ℕ := fun k => if k = i ∨ k = j then 2 else 0
  have h := integral_prod_baryCoords_pow_stdSimplexProb m r
  have hpt : ∀ y : Fin m → ℝ,
      ∏ k : Fin (m + 1), (baryCoords m y k) ^ (r k) =
        (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2 := by
    intro y
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
    · rw [Finset.prod_pair hij]; simp [r]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [r, hk.1, hk.2]
  simp_rw [hpt] at h
  rw [h]
  have hsum : ∑ k : Fin (m + 1), r k = 4 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
    · rw [Finset.sum_pair hij]; simp [r]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [r, hk.1, hk.2]
  have hprod : ∏ k : Fin (m + 1), ((r k).factorial : ℝ) = 4 := by
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin (m + 1))))]
    · rw [Finset.prod_pair hij]; norm_num [r, Nat.factorial_two]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [r, hk.1, hk.2]
  rw [hsum, hprod,
    show m + 4 = (m + 3) + 1 by omega, Nat.factorial_succ,
    show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ,
    show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ]
  have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp [hne]
  ring

/-! ### 4. Quadratic Interpolation Gap, Barycentric Energy, and Simplex Isoperimetry -/

section QuadraticGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic interpolation gap `W_v(w) = ∑ i, w i * ‖v i‖² - ‖∑ i, w i • v i‖²`. -/
@[expose]
def simplexQuadGap {k : ℕ} (v : Fin k → E) (w : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, w i * ‖v i‖ ^ 2 - ‖∑ i : Fin k, w i • v i‖ ^ 2

/-- Pairwise edge-length representation of `simplexQuadGap` when `∑ w i = 1`:
`W_v(w) = (1 / 2) * ∑ i, ∑ j, w i * w j * ‖v i - v j‖²`. -/
theorem simplexQuadGap_eq_half_sum_sq {k : ℕ} (v : Fin k → E) {w : Fin k → ℝ}
    (hw : ∑ i : Fin k, w i = 1) :
    simplexQuadGap v w =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i - v j‖ ^ 2 := by
  have hinner :
      ‖∑ i : Fin k, w i • v i‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪v i, v j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hsum_norm :
      ∑ i : Fin k, w i * ‖v i‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j : Fin k, w i * w j * ‖v i‖ ^ 2 = (∑ j : Fin k, w j) * (w i * ‖v i‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hw, one_mul]
  have hsym :
      ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v j‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexp :
      ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i - v j‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i‖ ^ 2 -
          2 * ∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪v i, v j⟫ +
          ∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v j‖ ^ 2 := by
    have hpt : ∀ i j : Fin k,
        w i * w j * ‖v i - v j‖ ^ 2 =
          w i * w j * ‖v i‖ ^ 2 - 2 * (w i * w j * ⟪v i, v j⟫) + w i * w j * ‖v j‖ ^ 2 := by
      intro i j; rw [norm_sub_sq_real]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold simplexQuadGap
  rw [hexp, hsym, ← hsum_norm, ← hinner]
  ring

/-- Vertex-distance representation of `simplexQuadGap` when `∑ w i = 1`:
`W_v(w) = ∑ i, w i * ‖(∑ j, w j • v j) - v i‖²`. -/
theorem simplexQuadGap_eq_sum_dist_sq {k : ℕ} (v : Fin k → E) {w : Fin k → ℝ}
    (hw : ∑ i : Fin k, w i = 1) :
    simplexQuadGap v w =
      ∑ i : Fin k, w i * ‖(∑ j : Fin k, w j • v j) - v i‖ ^ 2 := by
  set x : E := ∑ j : Fin k, w j • v j
  have hexp :
      ∑ i : Fin k, w i * ‖x - v i‖ ^ 2 =
        (∑ i : Fin k, w i) * ‖x‖ ^ 2 - 2 * ⟪x, ∑ i : Fin k, w i • v i⟫ +
          ∑ i : Fin k, w i * ‖v i‖ ^ 2 := by
    have hpt : ∀ i : Fin k,
        w i * ‖x - v i‖ ^ 2 =
          w i * ‖x‖ ^ 2 - 2 * ⟪x, w i • v i⟫ + w i * ‖v i‖ ^ 2 := fun i => by
      rw [norm_sub_sq_real, inner_smul_right]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← inner_sum]
  rw [hexp, hw, one_mul, real_inner_self_eq_norm_sq]
  unfold simplexQuadGap
  ring

/-- Circumsphere representation of `simplexQuadGap`: if all vertices lie on `sphere z R` and
`∑ w i = 1`, then `W_v(w) = R ^ 2 - ‖(∑ i, w i • v i) - z‖ ^ 2`. -/
theorem simplexQuadGap_eq_circumradius_sub {k : ℕ} (v : Fin k → E) {w : Fin k → ℝ}
    (hw : ∑ i : Fin k, w i = 1) {z : E} {R : ℝ} (hcirc : ∀ i, ‖v i - z‖ = R) :
    simplexQuadGap v w = R ^ 2 - ‖(∑ i : Fin k, w i • v i) - z‖ ^ 2 := by
  set u : Fin k → E := fun i => v i - z
  have hx : (∑ i : Fin k, w i • v i) - z = ∑ i : Fin k, w i • u i := by
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  have hgap : simplexQuadGap v w = simplexQuadGap u w := by
    rw [simplexQuadGap_eq_half_sum_sq v hw, simplexQuadGap_eq_half_sum_sq u hw]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    have hsub : u i - u j = v i - v j := by dsimp [u]; abel
    rw [hsub]
  rw [hgap, hx]
  unfold simplexQuadGap
  simp_rw [show ∀ i : Fin k, ‖u i‖ = R from hcirc, ← Finset.sum_mul, hw, one_mul]

/-- Nonnegativity of `simplexQuadGap` for convex weights. -/
theorem simplexQuadGap_nonneg {k : ℕ} (v : Fin k → E) {w : Fin k → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1) :
    0 ≤ simplexQuadGap v w := by
  rw [simplexQuadGap_eq_sum_dist_sq v hw1]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)

/-- Expected quadratic interpolation gap over the standard simplex:
`E[W_v(Λ)] = (1 / (2 (m + 1)(m + 2))) * ∑ i, ∑ j, ‖v i - v j‖²`. -/
theorem integral_simplexQuadGap_stdSimplexProb {m : ℕ} (v : Fin (m + 1) → E) :
    ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) =
      (1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) *
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖v i - v j‖ ^ 2 := by
  have hpt : ∀ y : Fin m → ℝ,
      simplexQuadGap v (baryCoords m y) =
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2 :=
    fun y => simplexQuadGap_eq_half_sum_sq v (sum_baryCoords m y)
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    integrable_stdSimplexProb_of_continuous
      (f := fun y : Fin m → ℝ =>
        ∑ j : Fin (m + 1), baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2)
      (continuous_finsetSum _ fun j _ =>
        ((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul continuous_const)]
  have hinner : ∀ i : Fin (m + 1),
      ∫ y, (∑ j : Fin (m + 1), baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2)
          ∂(stdSimplexProb m) =
        (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) * ∑ j : Fin (m + 1), ‖v i - v j‖ ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      integrable_stdSimplexProb_of_continuous
        (f := fun y : Fin m → ℝ => baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2)
        (((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul continuous_const),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    by_cases hij : i = j
    · subst hij; simp
    · rw [integral_baryCoords_mul_baryCoords_stdSimplexProb m hij]
  simp_rw [hinner, ← Finset.mul_sum]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm1_ne, hm2_ne]

/-- Vertex-variance form of the expected quadratic interpolation gap:
`E[W_v(Λ)] = (1 / (m + 2)) * ∑ i, ‖v i - avg v‖²`. -/
theorem integral_simplexQuadGap_eq_vertex_variance {m : ℕ} (v : Fin (m + 1) → E) :
    ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) =
      (1 / ((m : ℝ) + 2)) *
        ∑ i : Fin (m + 1), ‖v i - (1 / ((m : ℝ) + 1)) • ∑ j : Fin (m + 1), v j‖ ^ 2 := by
  set k : ℝ := (m : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  set c : E := (1 / k) • ∑ j : Fin (m + 1), v j
  have hsum_zero : ∑ i : Fin (m + 1), (v i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [c]
    rw [smul_smul]
    have hmul : ((m + 1 : ℕ) : ℝ) * (1 / k) = 1 := by
      dsimp only [k]; push_cast; field_simp [hk_pos.ne']
    rw [hmul, one_smul, sub_self]
  have hpair :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖v i - v j‖ ^ 2 =
        2 * k * ∑ i : Fin (m + 1), ‖v i - c‖ ^ 2 := by
    have hpt : ∀ i j : Fin (m + 1),
        ‖v i - v j‖ ^ 2 = ‖v i - c‖ ^ 2 - 2 * ⟪v i - c, v j - c⟫ + ‖v j - c‖ ^ 2 := by
      intro i j
      have : v i - v j = (v i - c) - (v j - c) := by abel
      rw [this, norm_sub_sq_real]
    have hcross : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), ⟪v i - c, v j - c⟫ = 0 := fun i => by
      rw [← inner_sum, hsum_zero, inner_zero_right]
    have hrow : ∀ i : Fin (m + 1),
        ∑ j : Fin (m + 1), ‖v i - v j‖ ^ 2 =
          ((m + 1 : ℕ) : ℝ) * ‖v i - c‖ ^ 2 + ∑ j : Fin (m + 1), ‖v j - c‖ ^ 2 := fun i => by
      simp_rw [hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross i,
        mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hk_cast : ((m + 1 : ℕ) : ℝ) = k := by dsimp only [k]; push_cast; ring
    rw [hk_cast]
    ring
  rw [integral_simplexQuadGap_stdSimplexProb, hpair]
  have hk_ne : k ≠ 0 := hk_pos.ne'
  dsimp only [k]
  field_simp [hk_ne]

/-- **Simplex Covariance-Trace Isoperimetric Bound:**
for any `(d + 1)` vertices `v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with centroid
`c = (1 / (d + 1)) • ∑ i, v i`,
$$d \cdot \frac{(d!)^{2 / d}}{(d + 1)^{1 / d}} \, \mathrm{vol}(\mathrm{conv}(v))^{2 / d}
  \le \sum_{i=0}^d \|v_i - c\|^2.$$ -/
theorem simplex_vertex_variance_ge_volume_rpow {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * (((d.factorial : ℝ) ^ (2 / (d : ℝ))) / ((d : ℝ) + 1) ^ (1 / (d : ℝ))) *
        (volume.real (convexHull ℝ (Set.range v))) ^ (2 / (d : ℝ)) ≤
      ∑ i : Fin (d + 1),
        ‖v i - (1 / ((d : ℝ) + 1)) • ∑ j : Fin (d + 1), v j‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set k : ℝ := (d : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  set c : EuclideanSpace ℝ (Fin d) := (1 / k) • ∑ j : Fin (d + 1), v j
  -- Define the symmetric PSD operator `M x = ∑ i, ⟪x, v i - c⟫ • (v i - c)`.
  let M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin (d + 1), rankOne (v i - c) (v i - c)
  have hM_symm : M.IsSymmetric := fun x y => by
    simp only [M, LinearMap.sum_apply, sum_inner, inner_sum, rankOne_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (v i - c) x, real_inner_comm (v i - c) y]
    ring
  have hM_psd : ∀ x, 0 ≤ ⟪M x, x⟫ := fun x => by
    simp only [M, LinearMap.sum_apply, sum_inner, inner_rankOne_self]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hM_trace : LinearMap.trace ℝ _ M = ∑ i : Fin (d + 1), ‖v i - c‖ ^ 2 := by
    simp only [M, map_sum, trace_rankOne, real_inner_self_eq_norm_sq]
  -- Compute `det M = (det E)² / (d + 1)` using `M = E ∘ (I - (1/(d+1)) 1 1ᵀ) ∘ Eᵀ`.
  let E_op : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x => ∑ j : Fin d, x.ofLp j • (v j.succ - v 0)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul, Finset.smul_sum] }
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))
  let C_op : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.id - (1 / k) • rankOne ones ones
  have hsum_e : ∑ j : Fin d, (v j.succ - v 0) = k • (c - v 0) := by
    have hsplit : ∑ i : Fin (d + 1), (v i - v 0) = ∑ j : Fin d, (v j.succ - v 0) := by
      rw [Fin.sum_univ_succ, sub_self, zero_add]
    rw [← hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub]
    have hc_mul : k • c = ∑ i : Fin (d + 1), v i := by
      dsimp only [c]; rw [smul_smul, mul_one_div_cancel hk_pos.ne', one_smul]
    have hk_cast : ((d + 1 : ℕ) : ℝ) = k := by dsimp only [k]; push_cast; ring
    rw [hc_mul, hk_cast]
  have hE_adj : ∀ y : EuclideanSpace ℝ (Fin d),
      LinearMap.adjoint E_op y = WithLp.toLp 2 (fun j : Fin d => ⟪v j.succ - v 0, y⟫) := by
    intro y
    refine ext_inner_left ℝ fun x => ?_
    rw [LinearMap.adjoint_inner_right]
    simp only [E_op, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_smul_left,
      RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hM_factor : M = E_op.comp (C_op.comp (LinearMap.adjoint E_op)) := by
    ext y
    have hE_y : LinearMap.adjoint E_op y = WithLp.toLp 2 (fun j : Fin d => ⟪v j.succ - v 0, y⟫) :=
      hE_adj y
    have hinner_ones : ⟪LinearMap.adjoint E_op y, ones⟫ = k * ⟪c - v 0, y⟫ := by
      rw [hE_y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [ones, star_trivial, one_mul]
      have : ∑ j : Fin d, ⟪v j.succ - v 0, y⟫ = ⟪∑ j : Fin d, (v j.succ - v 0), y⟫ :=
        (sum_inner ..).symm
      rw [this, hsum_e, inner_smul_left, RCLike.conj_to_real]
    have hE_ones : E_op ones = k • (c - v 0) := by
      simp only [E_op, LinearMap.coe_mk, AddHom.coe_mk, ones, one_smul]
      exact hsum_e
    have hrhs : E_op (C_op (LinearMap.adjoint E_op y)) =
        (∑ j : Fin d, ⟪v j.succ - v 0, y⟫ • (v j.succ - v 0)) -
          k • (⟪c - v 0, y⟫ • (c - v 0)) := by
      simp only [C_op, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        rankOne_apply, map_sub, map_smul, hE_ones, hinner_ones]
      have h1 : E_op (LinearMap.adjoint E_op y) =
          ∑ j : Fin d, ⟪v j.succ - v 0, y⟫ • (v j.succ - v 0) := by
        rw [hE_y]; rfl
      rw [h1]
      congr 1
      rw [smul_smul, smul_smul, smul_smul]
      have hcoef : 1 / k * (k * ⟪c - v 0, y⟫) * k = k * ⟪c - v 0, y⟫ := by
        field_simp [hk_pos.ne']
      rw [hcoef]
    have hlhs : M y =
        (∑ j : Fin d, ⟪v j.succ - v 0, y⟫ • (v j.succ - v 0)) -
          k • (⟪c - v 0, y⟫ • (c - v 0)) := by
      have hsplit : ∑ i : Fin (d + 1), ⟪v i - v 0, y⟫ • (v i - v 0) =
          ∑ j : Fin d, ⟪v j.succ - v 0, y⟫ • (v j.succ - v 0) := by
        rw [Fin.sum_univ_succ, sub_self, inner_zero_left, zero_smul, zero_add]
      rw [← hsplit]
      have hMy : M y = ∑ i : Fin (d + 1), ⟪v i - c, y⟫ • (v i - c) := by
        simp only [M, LinearMap.sum_apply, rankOne_apply]
        refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
      rw [hMy]
      have hsum0 : ∑ i : Fin (d + 1), (v i - c) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
        dsimp only [c]
        rw [smul_smul]
        have hmul : ((d + 1 : ℕ) : ℝ) * (1 / k) = 1 := by
          dsimp only [k]; push_cast; field_simp [hk_pos.ne']
        rw [hmul, one_smul, sub_self]
      have hsum0_in : ∑ i : Fin (d + 1), ⟪v i - c, y⟫ = 0 := by
        rw [← sum_inner, hsum0, inner_zero_left]
      have hexp : ∑ i : Fin (d + 1), ⟪v i - v 0, y⟫ • (v i - v 0) =
          (∑ i : Fin (d + 1), ⟪v i - c, y⟫ • (v i - c)) +
            k • (⟪c - v 0, y⟫ • (c - v 0)) := by
        have hpt : ∀ i : Fin (d + 1),
            ⟪v i - v 0, y⟫ • (v i - v 0) =
              ⟪v i - c, y⟫ • (v i - c) + ⟪v i - c, y⟫ • (c - v 0) +
                ⟪c - v 0, y⟫ • (v i - c) + ⟪c - v 0, y⟫ • (c - v 0) := by
          intro i
          have : v i - v 0 = (v i - c) + (c - v 0) := by abel
          rw [this, inner_add_left, add_smul, smul_add, smul_add]
          abel
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_smul, hsum0_in, zero_smul, add_zero,
          ← Finset.smul_sum, hsum0, smul_zero, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        have hk_cast : ((d + 1 : ℕ) : ℝ) = k := by dsimp only [k]; push_cast; ring
        rw [← Nat.cast_smul_eq_nsmul ℝ, hk_cast, smul_assoc]
      rw [hexp, add_sub_cancel_right]
    simp only [LinearMap.comp_apply]
    rw [hlhs, hrhs]
  -- Compute `det C_op = 1 / (d + 1)` via an orthonormal basis containing `u`.
  have hdet_C : LinearMap.det C_op = 1 / k := by
    have hones_norm_sq : ‖ones‖ ^ 2 = d := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ones]
    let u : EuclideanSpace ℝ (Fin d) := (Real.sqrt d)⁻¹ • ones
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)),
        show ‖ones‖ = Real.sqrt d by
          rw [← Real.sqrt_sq (norm_nonneg ones), hones_norm_sq],
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne']
    have hC_apply : ∀ x, C_op x = x - ((d : ℝ) / k) • (⟪u, x⟫ • u) := fun x => by
      simp only [C_op, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        rankOne_apply, u, inner_smul_left, RCLike.conj_to_real, smul_smul]
      congr 1
      have hsq : (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
      have hcoef : (d : ℝ) / k * ((Real.sqrt (d : ℝ))⁻¹ * ⟪ones, x⟫ * (Real.sqrt (d : ℝ))⁻¹) =
          1 / k * ⟪x, ones⟫ := by
        calc
          (d : ℝ) / k * ((Real.sqrt (d : ℝ))⁻¹ * ⟪ones, x⟫ * (Real.sqrt (d : ℝ))⁻¹)
            = (d : ℝ) * ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹) * (1 / k * ⟪ones, x⟫) := by
                ring
          _ = (d : ℝ) * (d : ℝ)⁻¹ * (1 / k * ⟪ones, x⟫) := by rw [hsq]
          _ = 1 / k * ⟪ones, x⟫ := by rw [mul_inv_cancel₀ hd_pos.ne', one_mul]
          _ = 1 / k * ⟪x, ones⟫ := by rw [real_inner_comm]
      rw [hcoef]
    -- Extend `u` to an orthonormal basis `b` of `EuclideanSpace ℝ (Fin d)`.
    have hcard_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = d - 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      have h2 : Module.finrank ℝ (ℝ ∙ u) = 1 :=
        finrank_span_singleton (fun h => by rw [h, norm_zero] at hu; norm_num at hu)
      rw [finrank_euclideanSpace_fin] at h1
      omega
    let b_orth := stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ
    let f : Fin d → EuclideanSpace ℝ (Fin d) := fun i =>
      if h : i.val = 0 then u else (b_orth ⟨i.val - 1, by omega⟩ : EuclideanSpace ℝ (Fin d))
    have hf_orth : Orthonormal ℝ f := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [f]; split_ifs
        · exact hu
        · exact b_orth.orthonormal.1 _
      · dsimp only [f]; split_ifs with hi hj
        · exact absurd (Fin.ext (hi.trans hj.symm)) hij
        · rw [real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b_orth _).2
        · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b_orth _).2
        · have hne : (⟨i.val - 1, by omega⟩ : Fin (Module.finrank ℝ (ℝ ∙ u)ᗮ)) ≠
              ⟨j.val - 1, by omega⟩ := fun h => hij (Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega))
          exact b_orth.orthonormal.2 hne
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      Module.Basis.toOrthonormalBasis (basisOfOrthonormalOfCardEqFinrank hf_orth (by simp))
        (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hf_orth)
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis C_op =
        Matrix.diagonal (fun i : Fin d => if i.val = 0 then 1 / k else 1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
        b.coe_toBasis, Matrix.diagonal_apply]
      have hbi : b i = f i := by
        dsimp only [b]
        rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      have hbj : b j = f j := by
        dsimp only [b]
        rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      rw [hbi, hbj, hC_apply]
      by_cases hj0 : j.val = 0
      · have hfj : f j = u := by simp [f, hj0]
        rw [hfj, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
        have hsub : u - ((d : ℝ) / k) • u = (1 / k) • u := by
          rw [show u - ((d : ℝ) / k) • u = (1 : ℝ) • u - ((d : ℝ) / k) • u by rw [one_smul],
            ← sub_smul]
          congr 1
          dsimp only [k]
          field_simp [hk_pos.ne']
          ring
        rw [hsub, inner_smul_right]
        by_cases hij : i = j
        · subst hij
          simp [hfj, hj0, hu]
        · rw [← hfj, hf_orth.2 hij, mul_zero]
          simp [hij]
      · have horth_uj : ⟪u, f j⟫ = 0 := by
          have : f j = (b_orth ⟨j.val - 1, by omega⟩ : EuclideanSpace ℝ (Fin d)) := by
            simp [f, hj0]
          rw [this, real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b_orth _).2
        rw [horth_uj, zero_smul, smul_zero, sub_zero]
        by_cases hij : i = j
        · subst hij
          simp [hj0, hf_orth.1 i]
        · rw [hf_orth.2 hij]
          simp [hij]
    rw [hdiag, Matrix.det_diagonal]
    rw [Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Relate `det E_op` to `det (simplexEdgeMatrix (fun i => (v i).ofLp))`.
  have hdet_E : LinearMap.det E_op = (simplexEdgeMatrix (fun i => (v i).ofLp)).det := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis]
    simp only [E_op, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_j : ∑ k : Fin d, (b j).ofLp k • (v k.succ - v 0) = v j.succ - v 0 := by
      rw [Finset.sum_eq_single j]
      · simp [b, EuclideanSpace.basisFun_apply]
      · intro k _ hkj; simp [b, EuclideanSpace.basisFun_apply, hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum_j]
    rfl
  have hdet_Eadj : LinearMap.det (LinearMap.adjoint E_op) = LinearMap.det E_op := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
      ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply,
      b.coe_toBasis, LinearMap.adjoint_inner_right E_op (b j) (b i), real_inner_comm]
  have hdet_M : LinearMap.det M =
      ((d.factorial : ℝ) ^ 2 / k) * (volume.real (convexHull ℝ (Set.range v))) ^ 2 := by
    rw [hM_factor, LinearMap.det_comp, LinearMap.det_comp, hdet_C, hdet_Eadj, hdet_E]
    have hvol : volume.real (convexHull ℝ (Set.range v)) =
        |(simplexEdgeMatrix (fun i => (v i).ofLp)).det| / (d.factorial : ℝ) := by
      rw [Measure.real, volume_convexHull_simplex_euclideanSpace_matrix,
        ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))]
    rw [hvol, div_pow, sq_abs]
    have hfact_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hfact_ne, hk_pos.ne']
  -- Spectral AM–GM on the nonnegative eigenvalues of `M`: `d * (det M)^(1/d) ≤ trace M`.
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdet_eig : LinearMap.det M = ∏ i : Fin d, hM_symm.eigenvalues hfin i :=
    hM_symm.det_eq_prod_eigenvalues hfin
  have htr_eig : LinearMap.trace ℝ _ M = ∑ i : Fin d, hM_symm.eigenvalues hfin i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (hM_symm.eigenvectorBasis hfin).toBasis,
      hM_symm.toMatrix_eigenvectorBasis hfin, Matrix.trace_diagonal]
    simp
  have heig_nn : ∀ i, 0 ≤ hM_symm.eigenvalues hfin i := fun i => by
    have h := hM_psd (hM_symm.eigenvectorBasis hfin i)
    rw [hM_symm.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, (hM_symm.eigenvectorBasis hfin).orthonormal.1 i, one_pow,
      mul_one] at h
    exact h
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
    (fun _ => (d : ℝ)⁻¹) (hM_symm.eigenvalues hfin)
    (fun _ _ => inv_nonneg.mpr hd_pos.le)
    (by simp [hd_pos.ne'])
    (fun i _ => heig_nn i)
  have hlhs_amgm :
      ∏ i : Fin d, (hM_symm.eigenvalues hfin i) ^ (d : ℝ)⁻¹ =
        (LinearMap.det M) ^ (1 / (d : ℝ)) := by
    rw [one_div, hdet_eig, Real.finsetProd_rpow _ _ (fun i _ => heig_nn i)]
  have hrhs_amgm :
      ∑ i : Fin d, (d : ℝ)⁻¹ * hM_symm.eigenvalues hfin i = (d : ℝ)⁻¹ * LinearMap.trace ℝ _ M := by
    rw [← Finset.mul_sum, ← htr_eig]
  rw [hlhs_amgm, hrhs_amgm] at hamgm
  have htr_ge : (d : ℝ) * (LinearMap.det M) ^ (1 / (d : ℝ)) ≤ LinearMap.trace ℝ _ M := by
    have h1 := mul_le_mul_of_nonneg_left hamgm hd_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h1
  rw [hM_trace, hdet_M] at htr_ge
  have hrpow_M :
      (((d.factorial : ℝ) ^ 2 / k) * (volume.real (convexHull ℝ (Set.range v))) ^ 2) ^
          (1 / (d : ℝ)) =
        (((d.factorial : ℝ) ^ (2 / (d : ℝ))) / k ^ (1 / (d : ℝ))) *
          (volume.real (convexHull ℝ (Set.range v))) ^ (2 / (d : ℝ)) := by
    rw [Real.mul_rpow (div_nonneg (sq_nonneg _) hk_pos.le) (sq_nonneg _),
      Real.div_rpow (sq_nonneg _) hk_pos.le,
      ← Real.rpow_natCast (d.factorial : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast (volume.real _) 2, ← Real.rpow_mul measureReal_nonneg]
    have h2 : (2 : ℕ) * (1 / (d : ℝ)) = 2 / (d : ℝ) := by push_cast; ring
    rw [h2]
  rw [hrpow_M, ← mul_assoc] at htr_ge
  exact htr_ge

end QuadraticGap

end

end ConvexGeom
