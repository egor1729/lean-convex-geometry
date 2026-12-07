/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Gnomonic
public import ConvexGeom.Spherical.Moments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Affine Blaschke–Petkantschin Formula for Hyperplanes

This module proves the affine Blaschke–Petkantschin formula for `(n + 1)`-tuples of points in
`ℝ^{n+1}` parametrized by their spanning hyperplane `H(u, p) = {z | ⟪z, u⟫ = p}`:
$$\int^-_{(\mathbb R^{n+1})^{n+1}} f(x)\,dx
  = \frac{1}{2} \int^-_{S^n} \int^-_{\mathbb R} \int^-_{(\mathbb R^n)^{n+1}}
    \mathrm{ofReal}\bigl|\det(\mathrm{edge}(y))\bigr|
      \cdot f\bigl(\mathrm{bpHyperplaneMap}\,u\,p\,y\bigr)\,dy\,dp\,d\sigma(u).$$

## Proof architecture

1. Pack `(p, t, y)` into an `(n + 1) × (n + 1)` matrix `X` (`p = X 0 0`, `t j = X j.succ 0`,
   `y i j = X i j.succ`) and define the endomorphism `bpCoordMap X i = p u(t) + Q_{u(t)} (0, y i)`.
2. Compute `|(fderiv ℝ bpCoordMap X).det| = (1 + ‖t‖²)^{-(n+1)/2} |det (simplexEdgeMatrix y)|`
   by left-conjugating with the row-wise Householder involution `Qrow` (`|det Qrow| = 1`),
   differentiating `⟪bpCoordMap X i, u(t)⟫ = p` to read off column `0` without ever differentiating
   `Q_u`, and evaluating the resulting block lower-triangular matrix via
   `Matrix.det_fromBlocks_zero₁₂` and `abs_det_gnomonicFrameMat`.
3. Show `bpCoordMap` maps `Sdom = {X | det(edge y) ≠ 0}` bijectively onto
   `Timg = {Z | det(Z j.succ k.succ - Z 0 k.succ) ≠ 0}`, whose complement has Lebesgue measure `0`.
4. Convert the `t`-integral to the upper hemisphere via
   `lintegral_toSphere_upperHemisphere_eq_gnomonic` and double to the full sphere via antipodal
   symmetry `(u, p) ↦ (-u, -p)`.

## Main statements

* `ConvexGeom.lintegral_affineBlaschkePetkantschin`: affine Blaschke–Petkantschin formula for
  hyperplanes.

## References

* [R. Schneider and W. Weil, *Stochastic and Integral Geometry*][schneiderweil2008], §7.2.
-/

open MeasureTheory Set Finset Metric
open scoped RealInnerProductSpace ENNReal Matrix Pointwise

namespace ConvexGeom

public section

/-! ### 1. Null-Determinant Helper Lemmas -/

/-- Measure-preserving column-0 split of `(Fin m → Fin (n + 1) → ℝ)`. -/
private noncomputable def colZeroSplitEquiv (m n : ℕ) :
    (Fin m → Fin (n + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin m → Fin n → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin m =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin m))

private lemma volume_preserving_colZeroSplitEquiv (m n : ℕ) :
    MeasurePreserving (colZeroSplitEquiv m n) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin m =>
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) volume volume :=
    volume_preserving_pi fun _ =>
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin m)
  exact h2.comp h1

/-- Singular `n × n` real matrices have Lebesgue measure zero. -/
private lemma volume_det_eq_zero : ∀ n : ℕ,
    (volume : Measure (Fin n → Fin n → ℝ)) {A | (Matrix.of A).det = 0} = 0
  | 0 => by
    have hempty : {A : Fin 0 → Fin 0 → ℝ | (Matrix.of A).det = 0} = ∅ := by
      ext A; simp
    rw [hempty, measure_empty]
  | n + 1 => by
    let S : Set (Fin (n + 1) → Fin (n + 1) → ℝ) := {A | (Matrix.of A).det = 0}
    have hS_meas : MeasurableSet S := by
      have hcont : Continuous (fun A : Fin (n + 1) → Fin (n + 1) → ℝ => (Matrix.of A).det) := by
        simp_rw [Matrix.det_apply']
        refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
        refine continuous_finsetProd Finset.univ fun i _ => ?_
        exact (continuous_apply i).comp (continuous_apply (σ i))
      exact (isClosed_eq hcont continuous_const).measurableSet
    have hvol : volume S = ∫⁻ A, S.indicator (fun _ => (1 : ℝ≥0∞)) A := by
      rw [lintegral_indicator hS_meas, setLIntegral_one]
    rw [hvol]
    let e := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) 0).symm
    have he := (volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) 0).symm
    rw [← he.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
    have hmeas_ind : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (e p)) :=
      (measurable_const.indicator hS_meas).comp e.measurable
    rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
    let N : Set (Fin n → Fin (n + 1) → ℝ) :=
      {B | (Matrix.of fun i j : Fin n => B i j.succ).det = 0}
    have hN : volume N = 0 := by
      have hcol : ∀ B : Fin n → Fin (n + 1) → ℝ,
          (colZeroSplitEquiv n n B).2 = fun i j => B i j.succ := fun _ => rfl
      have hpre : N = (colZeroSplitEquiv n n) ⁻¹'
          (Set.univ ×ˢ {C : Fin n → Fin n → ℝ | (Matrix.of C).det = 0}) := by
        ext B; simp [N, hcol]
      have hmeasC : MeasurableSet {C : Fin n → Fin n → ℝ | (Matrix.of C).det = 0} := by
        have hcont : Continuous (fun C : Fin n → Fin n → ℝ => (Matrix.of C).det) := by
          simp_rw [Matrix.det_apply']
          refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
          refine continuous_finsetProd Finset.univ fun i _ => ?_
          exact (continuous_apply i).comp (continuous_apply (σ i))
        exact (isClosed_eq hcont continuous_const).measurableSet
      rw [hpre, (volume_preserving_colZeroSplitEquiv n n).measure_preimage
        (MeasurableSet.univ.prod hmeasC).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, volume_det_eq_zero n, mul_zero]
    refine (lintegral_eq_zero_iff' hmeas_ind.lintegral_prod_left.aemeasurable).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hN] with B hB
    have hBne : (Matrix.of fun i j : Fin n => B i j.succ).det ≠ 0 := hB
    let c : Fin (n + 1) → ℝ := fun j =>
      (-1 : ℝ) ^ (j : ℕ) * (Matrix.of fun i k : Fin n => B i (j.succAbove k)).det
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun r => ∑ j : Fin (n + 1), c j * r j
        map_add' := fun r₁ r₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a r => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker : ∀ r : Fin (n + 1) → ℝ, e (r, B) ∈ S ↔ r ∈ LinearMap.ker L := fun r => by
      have he_eq : e (r, B) = Fin.cons r B := by
        ext i j; refine Fin.cases (by simp [e]) (fun k => by simp [e]) i
      change (Matrix.of (e (r, B))).det = 0 ↔ L r = 0
      rw [he_eq, Matrix.det_succ_row_zero]
      have hsum : ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) * Matrix.of (Fin.cons r B) 0 j *
          ((Matrix.of (Fin.cons r B)).submatrix Fin.succ j.succAbove).det = L r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (Matrix.of (Fin.cons r B)).submatrix Fin.succ j.succAbove =
            Matrix.of (fun i k : Fin n => B i (j.succAbove k)) := by
          ext i k; simp
        rw [hsub]; dsimp only [L, c]; simp; ring
      rw [hsum]
    have hne_top : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have h0 : L (Pi.single 0 (1 : ℝ)) = 0 := by
        change Pi.single (0 : Fin (n + 1)) (1 : ℝ) ∈ LinearMap.ker L
        rw [htop]; trivial
      have hval : L (Pi.single 0 (1 : ℝ)) = c 0 := by
        let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
        change ∑ j : Fin (n + 1), c j * e0 j = c 0
        rw [Finset.sum_eq_single 0]
        · simp [e0]
        · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hval] at h0
      have hc0 : c 0 = (Matrix.of fun i k : Fin n => B i k.succ).det := by simp [c]
      rw [hc0] at h0
      exact hBne h0
    have hind : (fun r => S.indicator (fun _ => (1 : ℝ≥0∞)) (e (r, B))) =
        (LinearMap.ker L : Set (Fin (n + 1) → ℝ)).indicator (fun _ => 1) := by
      ext r; by_cases hr : r ∈ LinearMap.ker L
      · simp [hr, (hker r).mpr hr]
      · simp [hr, mt (hker r).mp hr]
    rw [hind, lintegral_indicator (LinearMap.ker L).isClosed_of_finiteDimensional.measurableSet,
      setLIntegral_one]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hne_top

/-- The complement of the non-degenerate edge-column image `T_img` has Lebesgue measure zero. -/
private lemma volume_bpImg_compl (n : ℕ) :
    (volume : Measure (Fin (n + 1) → Fin (n + 1) → ℝ))
      {Z | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det = 0} = 0 := by
  let S : Set (Fin (n + 1) → Fin (n + 1) → ℝ) :=
    {Z | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det = 0}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun Z : Fin (n + 1) → Fin (n + 1) → ℝ =>
        (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det) := by
      simp_rw [Matrix.det_apply']
      refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      exact ((continuous_apply i.succ).comp (continuous_apply (σ i).succ)).sub
        ((continuous_apply i.succ).comp (continuous_apply 0))
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [show volume S = ∫⁻ Z, S.indicator (fun _ => (1 : ℝ≥0∞)) Z by
    rw [lintegral_indicator hS_meas, setLIntegral_one]]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) 0).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) 0).symm
  rw [← he.lintegral_comp_emb e.measurableEmbedding, Measure.volume_eq_prod]
  have hmeas_ind : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → Fin (n + 1) → ℝ) =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (e p)) :=
    (measurable_const.indicator hS_meas).comp e.measurable
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  refine (lintegral_eq_zero_iff' hmeas_ind.lintegral_prod_right'.aemeasurable).mpr
    (Filter.Eventually.of_forall fun z0 => ?_)
  let N : Set (Fin n → Fin (n + 1) → ℝ) :=
    {B | (Matrix.of fun j k : Fin n => B j k.succ).det = 0}
  have hN : volume N = 0 := by
    have hcol : ∀ B : Fin n → Fin (n + 1) → ℝ,
        (colZeroSplitEquiv n n B).2 = fun j k => B j k.succ := fun _ => rfl
    have hpre : N = (colZeroSplitEquiv n n) ⁻¹'
        (Set.univ ×ˢ {C : Fin n → Fin n → ℝ | (Matrix.of C).det = 0}) := by
      ext B; simp [N, hcol]
    have hmeasC : MeasurableSet {C : Fin n → Fin n → ℝ | (Matrix.of C).det = 0} := by
      have hcont : Continuous (fun C : Fin n → Fin n → ℝ => (Matrix.of C).det) := by
        simp_rw [Matrix.det_apply']
        refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
        refine continuous_finsetProd Finset.univ fun i _ => ?_
        exact (continuous_apply i).comp (continuous_apply (σ i))
      exact (isClosed_eq hcont continuous_const).measurableSet
    rw [hpre, (volume_preserving_colZeroSplitEquiv n n).measure_preimage
      (MeasurableSet.univ.prod hmeasC).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, volume_det_eq_zero n, mul_zero]
  have hshift : ∀ B : Fin n → Fin (n + 1) → ℝ,
      S.indicator (fun _ => (1 : ℝ≥0∞)) (e (z0, B)) =
        N.indicator (fun _ => (1 : ℝ≥0∞)) (B - fun _ => z0) := fun B => by
    have he_eq : e (z0, B) = Fin.cons z0 B := by
      ext i j; refine Fin.cases (by simp [e]) (fun k => by simp [e]) i
    have hiff : e (z0, B) ∈ S ↔ (B - fun _ => z0) ∈ N := by simp [S, N, he_eq]
    by_cases h : (B - fun _ => z0) ∈ N
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  simp_rw [hshift]
  have hmp_sub := measurePreserving_sub_right (volume : Measure (Fin n → Fin (n + 1) → ℝ))
    (fun _ : Fin n => z0)
  rw [hmp_sub.lintegral_comp_emb (MeasurableEquiv.subRight _).measurableEmbedding]
  have hN_meas : MeasurableSet N := by
    have hcont : Continuous (fun B : Fin n → Fin (n + 1) → ℝ =>
        (Matrix.of fun j k : Fin n => B j k.succ).det) := by
      simp_rw [Matrix.det_apply']
      refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      exact (continuous_apply i.succ).comp (continuous_apply (σ i))
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [lintegral_indicator hN_meas, setLIntegral_one, hN]
  rfl

/-! ### 2. Hyperplane Coordinate Endomorphism, Jacobian, and Bijectivity -/

/-- Coordinate endomorphism on `M := Fin (n + 1) → Fin (n + 1) → ℝ` sending `(p, t, y)` packed as
`p = X 0 0`, `t j = X j.succ 0`, `y i j = X i j.succ` to `(p • u(t) + Q_{u(t)} (0, y i))`. -/
private noncomputable def bpCoordMap {n : ℕ} (X : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  let t : Fin n → ℝ := fun j => X j.succ 0
  let u := gnomonicUnit t
  fun i => X 0 0 • u + householderVec u (Fin.cons 0 (fun j => X i j.succ))

private lemma differentiableAt_bpCoordMap {n : ℕ} (X : Fin (n + 1) → Fin (n + 1) → ℝ) :
    DifferentiableAt ℝ (bpCoordMap (n := n)) X := by
  let M := Fin (n + 1) → Fin (n + 1) → ℝ
  let tMap : M → (Fin n → ℝ) := fun W j => W j.succ 0
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  have ht_diff : DifferentiableAt ℝ tMap X :=
    differentiableAt_pi.mpr fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) j.succ)).differentiableAt
  have hu_diff : DifferentiableAt ℝ (fun W => gnomonicUnit (tMap W)) X :=
    (hasFDerivAt_gnomonicUnit (tMap X)).differentiableAt.comp X ht_diff
  have hu_coord : ∀ a : Fin (n + 1), DifferentiableAt ℝ (fun W => gnomonicUnit (tMap W) a) X :=
    fun a => (differentiableAt_pi.mp hu_diff) a
  have hden_ne : 1 + gnomonicUnit (tMap X) 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos (tMap X)]
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun a => ?_
  have hX : ∀ b c : Fin (n + 1), DifferentiableAt ℝ (fun W : M => W b c) X := fun b c =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => Fin (n + 1) → ℝ) b)).differentiableAt
  have hcons : ∀ k : Fin (n + 1), DifferentiableAt ℝ
      (fun W : M => (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) k) X :=
    fun k => Fin.cases (differentiableAt_const 0) (fun j => hX i j.succ) k
  have hv : ∀ k : Fin (n + 1), DifferentiableAt ℝ
      (fun W : M => gnomonicUnit (tMap W) k + e0 k) X := fun k =>
    (hu_coord k).add (differentiableAt_const (e0 k))
  have hdot : DifferentiableAt ℝ
      (fun W : M => ∑ k : Fin (n + 1),
        (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) k *
          (gnomonicUnit (tMap W) k + e0 k)) X :=
    DifferentiableAt.fun_sum fun k _ => (hcons k).mul (hv k)
  have hterm1 : DifferentiableAt ℝ (fun W : M => W 0 0 * gnomonicUnit (tMap W) a) X :=
    (hX 0 0).mul (hu_coord a)
  have hden : DifferentiableAt ℝ (fun W : M => 1 + gnomonicUnit (tMap W) 0) X :=
    (differentiableAt_const (c := (1 : ℝ))).add (hu_coord 0)
  have hinv : DifferentiableAt ℝ (fun W : M => (1 + gnomonicUnit (tMap W) 0)⁻¹) X :=
    hden.inv hden_ne
  have hterm2_inv : DifferentiableAt ℝ
      (fun W : M => (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) a -
        ((∑ k : Fin (n + 1),
          (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) k *
            (gnomonicUnit (tMap W) k + e0 k)) *
          (1 + gnomonicUnit (tMap W) 0)⁻¹) * (gnomonicUnit (tMap W) a + e0 a)) X :=
    (hcons a).sub ((hdot.mul hinv).mul (hv a))
  have hterm2 : DifferentiableAt ℝ
      (fun W : M => (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) a -
        ((∑ k : Fin (n + 1),
          (Fin.cons (0 : ℝ) (fun j : Fin n => W i j.succ) : Fin (n + 1) → ℝ) k *
            (gnomonicUnit (tMap W) k + e0 k)) /
          (1 + gnomonicUnit (tMap W) 0)) * (gnomonicUnit (tMap W) a + e0 a)) X :=
    hterm2_inv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W => by simp [div_eq_mul_inv])
  exact hterm1.add hterm2

/-- Exact Jacobian determinant of `bpCoordMap` via Householder row-conjugation and block
triangularity (without explicitly differentiating `householderVec`). -/
private lemma abs_det_fderiv_bpCoordMap {n : ℕ} (X : Fin (n + 1) → Fin (n + 1) → ℝ) :
    |(fderiv ℝ (bpCoordMap (n := n)) X).det| =
      (gnomonicDenom (fun j => X j.succ 0)) ^ (-((n + 1 : ℝ) / 2)) *
        |(simplexEdgeMatrix (fun i j => X i j.succ)).det| := by
  let M := Fin (n + 1) → Fin (n + 1) → ℝ
  let p : ℝ := X 0 0
  let t : Fin n → ℝ := fun j => X j.succ 0
  let y : Fin (n + 1) → Fin n → ℝ := fun i j => X i j.succ
  let u : Fin (n + 1) → ℝ := gnomonicUnit t
  have hu : vecDot u u = 1 := by simpa [u, vecDot, sq] using gnomonicUnit_norm_sq t
  have hu0 : 1 + u 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
  have hdiff : DifferentiableAt ℝ (bpCoordMap (n := n)) X := differentiableAt_bpCoordMap X
  -- Row-wise Householder involution `Qrow : M →ₗ[ℝ] M`, satisfying `Qrow ∘ Qrow = id`.
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  let Qlin : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := householderVec u
      map_add' := fun x₁ x₂ => by
        ext a
        change (x₁ a + x₂ a) -
            (∑ k, (x₁ k + x₂ k) * (u + e0) k) / (1 + u 0) * (u + e0) a =
          (x₁ a - (∑ k, x₁ k * (u + e0) k) / (1 + u 0) * (u + e0) a) +
          (x₂ a - (∑ k, x₂ k * (u + e0) k) / (1 + u 0) * (u + e0) a)
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        ext a
        change (c * x a) -
            (∑ k, (c * x k) * (u + e0) k) / (1 + u 0) * (u + e0) a =
          c * (x a - (∑ k, x k * (u + e0) k) / (1 + u 0) * (u + e0) a)
        simp only [mul_assoc, ← Finset.mul_sum]
        ring }
  let Qrow : M →ₗ[ℝ] M :=
    { toFun := fun Z i => Qlin (Z i)
      map_add' := fun Z₁ Z₂ => by ext i a; exact congrFun (Qlin.map_add (Z₁ i) (Z₂ i)) a
      map_smul' := fun c Z => by ext i a; exact congrFun (Qlin.map_smul c (Z i)) a }
  have hQinv : Qrow.comp Qrow = LinearMap.id := by
    apply LinearMap.ext; intro Z; ext i a
    exact congrFun (householderVec_involutive hu hu0 (Z i)) a
  have hQdet : |Qrow.det| = 1 := by
    have hsq : Qrow.det ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hQinv, LinearMap.det_id]
    nlinarith [sq_abs Qrow.det, abs_nonneg Qrow.det]
  let T : M →ₗ[ℝ] M := Qrow.comp (fderiv ℝ (bpCoordMap (n := n)) X : M →ₗ[ℝ] M)
  have hdetT : |(fderiv ℝ (bpCoordMap (n := n)) X).det| = |T.det| := by
    change |LinearMap.det (fderiv ℝ (bpCoordMap (n := n)) X : M →ₗ[ℝ] M)| = |T.det|
    rw [show T.det = Qrow.det * LinearMap.det (fderiv ℝ (bpCoordMap (n := n)) X : M →ₗ[ℝ] M)
      from LinearMap.det_comp _ _, abs_mul, hQdet, one_mul]
  -- Split `M` into `(col 0) ⊕ (cols 1..n)`.
  let ι := Fin (n + 1) ⊕ (Fin (n + 1) × Fin n)
  let eSplit : M ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun Z s => Sum.casesOn s (fun i => Z i 0) (fun q => Z q.1 q.2.succ)
      invFun := fun v i a => Fin.cases (v (Sum.inl i)) (fun j => v (Sum.inr (i, j))) a
      left_inv := fun Z => by ext i a; refine Fin.cases rfl (fun j => rfl) a
      right_inv := fun v => by ext s; cases s <;> rfl
      map_add' := fun Z₁ Z₂ => by ext s; cases s <;> rfl
      map_smul' := fun c Z => by ext s; cases s <;> rfl }
  -- Helper: directional derivative of `bpCoordMap` along `δX`.
  have hdir : ∀ δX : M, HasDerivAt (fun s : ℝ => bpCoordMap (X + s • δX))
      ((fderiv ℝ (bpCoordMap (n := n)) X) δX) 0 := fun δX => by
    have hγ : HasDerivAt (fun s : ℝ => X + s • δX) δX 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δX).const_add X
    have hX0 : X + (0 : ℝ) • δX = X := by simp
    have hfd : HasFDerivAt (bpCoordMap (n := n)) (fderiv ℝ (bpCoordMap (n := n)) X)
        (X + (0 : ℝ) • δX) := hX0.symm ▸ hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ
  -- Compute `T` on the three basis types.
  have hT_y : ∀ (i₀ : Fin (n + 1)) (k₀ : Fin n),
      let δX := eSplit.symm (Pi.single (Sum.inr (i₀, k₀)) 1)
      T δX = δX := fun i₀ k₀ => by
    intro δX
    have hδ0 : ∀ i : Fin (n + 1), δX i 0 = 0 := fun i => by simp [δX, eSplit]
    have hline : ∀ s : ℝ, bpCoordMap (X + s • δX) =
        bpCoordMap X + s • (fun i => householderVec u (Fin.cons 0 (fun j => δX i j.succ))) := by
      intro s; ext i a
      have ht_eq : (fun j : Fin n => (X + s • δX) j.succ 0) = t := by
        ext j; change X j.succ 0 + s * δX j.succ 0 = t j; rw [hδ0]; simp [t]
      have hp_eq : (X + s • δX) 0 0 = p := by
        change X 0 0 + s * δX 0 0 = p; rw [hδ0]; simp [p]
      have hcons_add : Fin.cons (0 : ℝ) (fun j : Fin n => (X + s • δX) i j.succ) =
          Fin.cons 0 (y i) + s • Fin.cons 0 (fun j : Fin n => δX i j.succ) := by
        ext b
        refine Fin.cases (by simp) (fun j => ?_) b
        change X i j.succ + s * δX i j.succ = y i j + s * δX i j.succ
        rfl
      have hQlin : householderVec u (Fin.cons 0 (y i) +
            s • Fin.cons 0 (fun j : Fin n => δX i j.succ)) =
          householderVec u (Fin.cons 0 (y i)) +
            s • householderVec u (Fin.cons 0 (fun j : Fin n => δX i j.succ)) := by
        change Qlin (Fin.cons 0 (y i) + s • Fin.cons 0 (fun j : Fin n => δX i j.succ)) =
          Qlin (Fin.cons 0 (y i)) + s • Qlin (Fin.cons 0 (fun j : Fin n => δX i j.succ))
        rw [Qlin.map_add, Qlin.map_smul]
      change (X + s • δX) 0 0 * gnomonicUnit (fun j => (X + s • δX) j.succ 0) a +
          householderVec (gnomonicUnit (fun j => (X + s • δX) j.succ 0))
            (Fin.cons 0 (fun j => (X + s • δX) i j.succ)) a =
        (bpCoordMap X i a) + s * householderVec u (Fin.cons 0 (fun j => δX i j.succ)) a
      rw [hp_eq, ht_eq, hcons_add, hQlin]
      simp only [bpCoordMap, p, t, u, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hderiv_y : HasDerivAt (fun s : ℝ => bpCoordMap (X + s • δX))
        (fun i => householderVec u (Fin.cons 0 (fun j => δX i j.succ))) 0 := by
      simp_rw [hline]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (fun i => householderVec u (Fin.cons 0 (fun j => δX i j.succ)))).const_add (bpCoordMap X)
    have hf_eq := (hdir δX).unique hderiv_y
    ext i a
    change householderVec u ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) a = δX i a
    rw [hf_eq, householderVec_involutive hu hu0]
    refine Fin.cases ?_ (fun j => by simp) a
    simp [hδ0]
  have hT_p : ∀ i : Fin (n + 1), T (eSplit.symm (Pi.single (Sum.inl 0) 1)) i 0 = -1 := by
    intro i
    let δX := eSplit.symm (Pi.single (Sum.inl 0) 1)
    have hline : ∀ s : ℝ, bpCoordMap (X + s • δX) = bpCoordMap X + s • (fun _ => u) := by
      intro s; ext b a
      have ht_eq : (fun j : Fin n => (X + s • δX) j.succ 0) = t := by
        ext j; change X j.succ 0 + s * δX j.succ 0 = t j
        have h0 : δX j.succ 0 = 0 := by
          simp [δX, eSplit, Pi.single_eq_of_ne (show (Sum.inl j.succ : ι) ≠ Sum.inl 0 by
            simp [Fin.succ_ne_zero])]
        simp [h0, t]
      have hy_eq : (fun j : Fin n => (X + s • δX) b j.succ) = y b := by
        ext j; change X b j.succ + s * δX b j.succ = y b j; simp [δX, eSplit, y]
      have hp_eq : (X + s • δX) 0 0 = p + s := by
        change X 0 0 + s * δX 0 0 = p + s; simp [δX, eSplit, p]
      change (X + s • δX) 0 0 * gnomonicUnit (fun j => (X + s • δX) j.succ 0) a +
          householderVec (gnomonicUnit (fun j => (X + s • δX) j.succ 0))
            (Fin.cons 0 (fun j => (X + s • δX) b j.succ)) a =
        bpCoordMap X b a + s * u a
      rw [hp_eq, ht_eq, hy_eq]
      simp only [bpCoordMap, p, t, u, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hderiv_p : HasDerivAt (fun s : ℝ => bpCoordMap (X + s • δX)) (fun _ => u) 0 := by
      simp_rw [hline]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin (n + 1) => u)).const_add
        (bpCoordMap X)
    have hf_eq := (hdir δX).unique hderiv_p
    change householderVec u ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) 0 = -1
    rw [hf_eq, householderVec_unit hu hu0]
    simp
  have hT_t : ∀ (i : Fin (n + 1)) (j : Fin n),
      T (eSplit.symm (Pi.single (Sum.inl j.succ) 1)) i 0 =
        ∑ k : Fin n, y i k * gnomonicFrameMat t k j := by
    intro i j
    let δX := eSplit.symm (Pi.single (Sum.inl j.succ) 1)
    let δt : Fin n → ℝ := Pi.single j 1
    have hconst : ∀ s : ℝ, vecDot (bpCoordMap (X + s • δX) i) (gnomonicUnit (t + s • δt)) = p := by
      intro s
      have ht_eq : (fun k : Fin n => (X + s • δX) k.succ 0) = t + s • δt := by
        ext k; change X k.succ 0 + s * δX k.succ 0 = t k + s * δt k
        by_cases hk : k = j
        · subst hk; simp [δX, δt, eSplit, t]
        · have hne : (Sum.inl k.succ : ι) ≠ Sum.inl j.succ := by
            intro h; exact hk (Fin.succ_inj.mp (Sum.inl.inj h))
          simp [δX, δt, eSplit, t, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
      have hp_eq : (X + s • δX) 0 0 = p := by
        change X 0 0 + s * δX 0 0 = p
        have hne : (Sum.inl 0 : ι) ≠ Sum.inl j.succ := by
          intro h; exact Fin.succ_ne_zero j (Sum.inl.inj h).symm
        simp [δX, eSplit, p, Pi.single_eq_of_ne hne]
      set us := gnomonicUnit (t + s • δt)
      have hus : vecDot us us = 1 := by simpa [us, vecDot, sq] using gnomonicUnit_norm_sq _
      have hus0 : 1 + us 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos (t + s • δt)]
      have hbp : bpCoordMap (X + s • δX) i =
          p • us + householderVec us (Fin.cons 0 (fun k => (X + s • δX) i k.succ)) := by
        ext a; simp only [bpCoordMap, ht_eq, hp_eq, us, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hbp]
      have hexp : vecDot (p • us + householderVec us (Fin.cons 0 (fun k => (X + s • δX) i k.succ)))
            us = p * vecDot us us +
              vecDot (householderVec us (Fin.cons 0 (fun k => (X + s • δX) i k.succ))) us := by
        dsimp only [vecDot]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
      rw [hexp, hus, dot_householderVec_cons_zero hus hus0, mul_one, add_zero]
    have hd_bp : ∀ a : Fin (n + 1), HasDerivAt (fun s : ℝ => bpCoordMap (X + s • δX) i a)
        ((fderiv ℝ (bpCoordMap (n := n)) X δX) i a) 0 := fun a =>
      hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hdir δX)) i) a
    have hd_u : ∀ a : Fin (n + 1), HasDerivAt (fun s : ℝ => gnomonicUnit (t + s • δt) a)
        (gnomonicDeriv t δt a) 0 := fun a => by
      have hγ : HasDerivAt (fun s : ℝ => t + s • δt) δt 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δt).const_add t
      have ht0 : t + (0 : ℝ) • δt = t := by simp
      have hfull := (show HasFDerivAt (gnomonicUnit (n := n)) (gnomonicDeriv t)
        (t + (0 : ℝ) • δt) from ht0.symm ▸ hasFDerivAt_gnomonicUnit t).comp_hasDerivAt 0 hγ
      exact hasDerivAt_pi.mp hfull a
    have hd_dot : HasDerivAt (fun s : ℝ => vecDot (bpCoordMap (X + s • δX) i)
        (gnomonicUnit (t + s • δt)))
        (vecDot ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) u +
          vecDot (bpCoordMap X i) (gnomonicDeriv t δt)) 0 := by
      have hsum : HasDerivAt (fun s : ℝ => ∑ a : Fin (n + 1),
          bpCoordMap (X + s • δX) i a * gnomonicUnit (t + s • δt) a)
          (∑ a : Fin (n + 1), ((fderiv ℝ (bpCoordMap (n := n)) X δX) i a *
            gnomonicUnit (t + (0 : ℝ) • δt) a +
            bpCoordMap (X + (0 : ℝ) • δX) i a * gnomonicDeriv t δt a)) 0 :=
        HasDerivAt.fun_sum fun a _ => (hd_bp a).mul (hd_u a)
      have heq_deriv : (∑ a : Fin (n + 1), ((fderiv ℝ (bpCoordMap (n := n)) X δX) i a *
            gnomonicUnit (t + (0 : ℝ) • δt) a +
            bpCoordMap (X + (0 : ℝ) • δX) i a * gnomonicDeriv t δt a)) =
          vecDot ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) u +
            vecDot (bpCoordMap X i) (gnomonicDeriv t δt) := by
        dsimp only [vecDot, u]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [heq_deriv] at hsum
      exact hsum
    have hd_zero : HasDerivAt (fun s : ℝ => vecDot (bpCoordMap (X + s • δX) i)
        (gnomonicUnit (t + s • δt))) 0 0 := by
      simp_rw [hconst]; exact hasDerivAt_const 0 p
    have hdot0 : vecDot ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) u +
        vecDot (bpCoordMap X i) (gnomonicDeriv t δt) = 0 := hd_dot.unique hd_zero
    have hT0 : T δX i 0 = -vecDot ((fderiv ℝ (bpCoordMap (n := n)) X δX) i) u := by
      have h0 : T δX i 0 =
          vecDot (householderVec u ((fderiv ℝ (bpCoordMap (n := n)) X δX) i)) e0 := by
        dsimp only [T, Qrow, Qlin, vecDot, e0]; rw [Finset.sum_eq_single 0]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [h0, householderVec_symm_dot, householderVec_e0 hu hu0]
      simp [vecDot, Finset.sum_neg_distrib]
    have hbp_dot : vecDot (bpCoordMap X i) (gnomonicDeriv t δt) =
        ∑ k : Fin n, y i k * gnomonicFrameMat t k j := by
      have hexp : vecDot (p • u + householderVec u (Fin.cons 0 (y i))) (gnomonicDeriv t δt) =
          p * vecDot u (gnomonicDeriv t δt) +
            vecDot (householderVec u (Fin.cons 0 (y i))) (gnomonicDeriv t δt) := by
        dsimp only [vecDot]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
      have hcomm : vecDot u (gnomonicDeriv t δt) = vecDot (gnomonicDeriv t δt) u :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      change vecDot (p • u + householderVec u (Fin.cons 0 (y i))) (gnomonicDeriv t δt) = _
      rw [hexp, hcomm, vecDot_gnomonicDeriv_unit, mul_zero, zero_add, householderVec_symm_dot]
      simp [vecDot, Fin.sum_univ_succ, gnomonicFrameMat, u, δt]
    linarith [hT0, hdot0, hbp_dot]
  -- Assemble the block matrix of `eSplit.conj T`.
  let L : Matrix ι ι ℝ := LinearMap.toMatrix' (eSplit.conj T)
  let Dmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a b => Fin.cases (Fin.cases (-1 : ℝ) (fun _ => 0) b)
      (fun k => Fin.cases (0 : ℝ) (fun j => gnomonicFrameMat t k j) b) a
  let Ablk : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := augmentedSimplexMatrix y * Dmat
  let Cblk : Matrix (Fin (n + 1) × Fin n) (Fin (n + 1)) ℝ := L.submatrix Sum.inr Sum.inl
  have hL_eq : L = Matrix.fromBlocks Ablk 0 Cblk 1 := by
    ext r c
    rcases r with i | ⟨i, k⟩ <;> rcases c with b | ⟨i₀, k₀⟩
    · simp only [Matrix.fromBlocks_apply₁₁, L, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
      change T (eSplit.symm (Pi.single (Sum.inl b) 1)) i 0 = (augmentedSimplexMatrix y * Dmat) i b
      refine Fin.cases ?_ (fun j => ?_) b
      · rw [hT_p i, Matrix.mul_apply, Fin.sum_univ_succ]
        have hrest : ∑ k : Fin n, augmentedSimplexMatrix y i k.succ * Dmat k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [Dmat]
        rw [hrest]; simp [Dmat]
      · rw [hT_t i j, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [Dmat]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, L, LinearMap.toMatrix'_apply,
        LinearEquiv.conj_apply]
      change T (eSplit.symm (Pi.single (Sum.inr (i₀, k₀)) 1)) i 0 = 0
      rw [hT_y i₀ k₀]; simp [eSplit]
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, L, LinearMap.toMatrix'_apply,
        LinearEquiv.conj_apply]
      change T (eSplit.symm (Pi.single (Sum.inr (i₀, k₀)) 1)) i k.succ =
        if (i, k) = (i₀, k₀) then 1 else 0
      rw [hT_y i₀ k₀]
      by_cases h : (i, k) = (i₀, k₀)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp [eSplit]
      · have hne : Sum.inr (α := Fin (n + 1)) (i, k) ≠ Sum.inr (i₀, k₀) := fun heq =>
          h (Sum.inr.inj heq)
        simp [eSplit, h, Pi.single_eq_of_ne hne]
  have hDmat_det : Dmat.det = -(gnomonicFrameMat t).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hzero : ∑ k : Fin n, (-1 : ℝ) ^ (k.succ : ℕ) * Dmat k.succ 0 *
        (Dmat.submatrix k.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [Dmat]
    have hsub : Dmat.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = gnomonicFrameMat t := by
      ext k j; simp [Dmat]
    have h00 : Dmat 0 0 = -1 := by simp [Dmat]
    rw [hzero, add_zero, hsub, h00, Fin.val_zero, pow_zero, one_mul, neg_one_mul]
  have hT_det : T.det = -(simplexEdgeMatrix y).det * (gnomonicFrameMat t).det := by
    rw [← LinearMap.det_conj T eSplit, ← LinearMap.det_toMatrix']
    change L.det = _
    rw [hL_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    dsimp only [Ablk]
    rw [Matrix.det_mul, det_augmentedSimplexMatrix_eq, hDmat_det]
    ring
  rw [hdetT, hT_det, neg_mul, abs_neg, abs_mul, abs_det_gnomonicFrameMat, mul_comm]

/-- Non-degenerate domain `S_dom` and image `T_img` for `bpCoordMap`: `bpCoordMap` maps `S_dom`
bijectively onto `T_img`. -/
private lemma bpCoordMap_bijOn (n : ℕ) :
    Set.BijOn (bpCoordMap (n := n))
      {X | (simplexEdgeMatrix (fun i j => X i j.succ)).det ≠ 0}
      {Z | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det ≠ 0} := by
  let Sdom : Set (Fin (n + 1) → Fin (n + 1) → ℝ) :=
    {X | (simplexEdgeMatrix (fun i j => X i j.succ)).det ≠ 0}
  let Timg : Set (Fin (n + 1) → Fin (n + 1) → ℝ) :=
    {Z | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det ≠ 0}
  change Set.BijOn (bpCoordMap (n := n)) Sdom Timg
  have hmem : ∀ X ∈ Sdom, bpCoordMap X ∈ Timg := fun X hX => by
    let t : Fin n → ℝ := fun j => X j.succ 0
    let y : Fin (n + 1) → Fin n → ℝ := fun i j => X i j.succ
    let u := gnomonicUnit t
    have hu : vecDot u u = 1 := by simpa [u, vecDot, sq] using gnomonicUnit_norm_sq t
    have hu0 : 1 + u 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
    let B : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun j k => bpCoordMap X j.succ k.succ - bpCoordMap X 0 k.succ
    change B.det ≠ 0
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have horth : ∀ j : Fin n,
        vecDot (householderVec u (Fin.cons 0 (y j.succ - y 0))) (Fin.cons 0 v) = 0 := fun j => by
      have hdiff : bpCoordMap X j.succ - bpCoordMap X 0 =
          householderVec u (Fin.cons 0 (y j.succ - y 0)) := by
        let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
        ext a
        change (X 0 0 * u a + ((Fin.cons 0 (y j.succ) : Fin (n + 1) → ℝ) a -
            vecDot (Fin.cons 0 (y j.succ)) (u + e0) / (1 + u 0) * (u + e0) a)) -
          (X 0 0 * u a + ((Fin.cons 0 (y 0) : Fin (n + 1) → ℝ) a -
            vecDot (Fin.cons 0 (y 0)) (u + e0) / (1 + u 0) * (u + e0) a)) =
          (Fin.cons 0 (y j.succ - y 0) : Fin (n + 1) → ℝ) a -
            vecDot (Fin.cons 0 (y j.succ - y 0)) (u + e0) / (1 + u 0) * (u + e0) a
        have hdot_sub : vecDot (Fin.cons 0 (y j.succ - y 0)) (u + e0) =
            vecDot (Fin.cons 0 (y j.succ)) (u + e0) - vecDot (Fin.cons 0 (y 0)) (u + e0) := by
          dsimp only [vecDot]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Fin.cases (by simp) (fun m => by simp; ring) k
        rw [hdot_sub]
        refine Fin.cases (by simp; ring) (fun m => by simp; ring) a
      rw [← hdiff]
      have hBv := congrFun hv_mul j
      simpa [vecDot, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hBv
    -- Apply `Q_u` symmetry: `Q_u (0, v)` has tail orthogonal to all `y j.succ - y 0`, hence 0.
    let w : Fin (n + 1) → ℝ := householderVec u (Fin.cons 0 v)
    have hwtail : (simplexEdgeMatrix y)ᵀ.mulVec (fun k => w k.succ) = 0 := by
      ext j
      have h0 := horth j
      rw [householderVec_symm_dot] at h0
      simpa [w, vecDot, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, simplexEdgeMatrix_apply]
        using h0
    have hdetT : (simplexEdgeMatrix y)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hX
    have hwt0 : (fun k : Fin n => w k.succ) = 0 := by
      have h1 := congrArg ((simplexEdgeMatrix y)ᵀ⁻¹).mulVec hwtail
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hw_eq : w = w 0 • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
      ext a; refine Fin.cases (by simp) (fun k => ?_) a
      have hk := congrFun hwt0 k
      simp [hk]
    have hv_eq : Fin.cons (0 : ℝ) v = (-w 0) • u := by
      let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
      have h1 : Fin.cons (0 : ℝ) v = householderVec u (w 0 • e0) := by
        rw [← hw_eq]; exact (householderVec_involutive hu hu0 _).symm
      have hsmul : householderVec u (w 0 • e0) = w 0 • householderVec u e0 := by
        ext a; dsimp only [householderVec, vecDot]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
      rw [h1, hsmul, householderVec_e0 hu hu0, smul_neg, neg_smul]
    have hw0 : w 0 = 0 := by
      have h0 := congrFun hv_eq 0
      simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, neg_mul] at h0
      have hu_pos : 0 < u 0 := gnomonicUnit_zero_pos t
      nlinarith
    apply hv_ne
    ext k
    have hk := congrFun hv_eq k.succ
    simpa [hw0] using hk
  have hinj : Set.InjOn (bpCoordMap (n := n)) Sdom := by
    intro X₁ hX₁ X₂ hX₂ hEq
    have hZ : bpCoordMap X₁ ∈ Timg := hmem X₁ hX₁
    let Z := bpCoordMap X₁
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => Z j.succ k.succ - Z 0 k.succ
    let c : Fin n → ℝ := fun j => Z j.succ 0 - Z 0 0
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hZ
    have ht_solve : ∀ X : Fin (n + 1) → Fin (n + 1) → ℝ, bpCoordMap X = Z →
        B.mulVec (fun j => X j.succ 0) = -c := fun X hXZ => by
      let t : Fin n → ℝ := fun j => X j.succ 0
      let u := gnomonicUnit t
      have hu : vecDot u u = 1 := by simpa [u, vecDot, sq] using gnomonicUnit_norm_sq t
      have hu0 : 1 + u 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
      have hdotZ : ∀ i : Fin (n + 1), vecDot (Z i) u = X 0 0 := fun i => by
        rw [← hXZ]
        dsimp only [bpCoordMap]
        have hexp : vecDot (X 0 0 • u + householderVec u (Fin.cons 0 (fun j => X i j.succ))) u =
            X 0 0 * vecDot u u +
              vecDot (householderVec u (Fin.cons 0 (fun j => X i j.succ))) u := by
          dsimp only [vecDot]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hexp, hu, dot_householderVec_cons_zero hu hu0, mul_one, add_zero]
      ext j
      have h0 : vecDot (Z j.succ) u - vecDot (Z 0) u = 0 := by rw [hdotZ j.succ, hdotZ 0, sub_self]
      have hdiff : vecDot (Z j.succ) u - vecDot (Z 0) u =
          (Real.sqrt (gnomonicDenom t))⁻¹ * (c j + (B.mulVec t) j) := by
        dsimp only [vecDot, u, gnomonicUnit, c, B, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
        simp only [Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul, mul_one]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.of_apply]; ring
      rw [hdiff] at h0
      have hs_ne : (Real.sqrt (gnomonicDenom t))⁻¹ ≠ 0 :=
        (inv_pos.mpr (Real.sqrt_pos.mpr (gnomonicDenom_pos t))).ne'
      have hsum0 : c j + (B.mulVec t) j = 0 := (mul_eq_zero.mp h0).resolve_left hs_ne
      simp only [Pi.neg_apply]; linarith
    have ht_eq : (fun j : Fin n => X₁ j.succ 0) = (fun j : Fin n => X₂ j.succ 0) := by
      have h1 := ht_solve X₁ rfl
      have h2 := ht_solve X₂ hEq.symm
      have h3 : B.mulVec (fun j => X₁ j.succ 0) = B.mulVec (fun j => X₂ j.succ 0) :=
        h1.trans h2.symm
      have h4 := congrArg B⁻¹.mulVec h3
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit] using h4
    set t := fun j : Fin n => X₁ j.succ 0
    set u := gnomonicUnit t
    have hu : vecDot u u = 1 := by simpa [u, vecDot, sq] using gnomonicUnit_norm_sq t
    have hu0 : 1 + u 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
    have hp_eq : X₁ 0 0 = X₂ 0 0 := by
      have hdot : ∀ X : Fin (n + 1) → Fin (n + 1) → ℝ,
          (fun j : Fin n => X j.succ 0) = t → vecDot (bpCoordMap X 0) u = X 0 0 := fun X htX => by
        dsimp only [bpCoordMap]; rw [htX]
        have hexp : vecDot (X 0 0 • u + householderVec u (Fin.cons 0 (fun j => X 0 j.succ))) u =
            X 0 0 * vecDot u u +
              vecDot (householderVec u (Fin.cons 0 (fun j => X 0 j.succ))) u := by
          dsimp only [vecDot]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hexp, hu, dot_householderVec_cons_zero hu hu0, mul_one, add_zero]
      rw [← hdot X₁ rfl, hEq, hdot X₂ ht_eq.symm]
    ext i a
    refine Fin.cases ?_ (fun j => ?_) a
    · refine Fin.cases hp_eq (fun j => congrFun ht_eq j) i
    · have hi : bpCoordMap X₁ i = bpCoordMap X₂ i := congrFun hEq i
      have hQ : householderVec u (Fin.cons 0 (fun k => X₁ i k.succ)) =
          householderVec u (Fin.cons 0 (fun k => X₂ i k.succ)) := by
        have h1 : bpCoordMap X₁ i = X₁ 0 0 • u +
            householderVec u (Fin.cons 0 (fun k => X₁ i k.succ)) := rfl
        have h2 : bpCoordMap X₂ i = X₁ 0 0 • u +
            householderVec u (Fin.cons 0 (fun k => X₂ i k.succ)) := by
          ext b; simp [bpCoordMap, ← hp_eq, ← ht_eq, u]
        rw [h1, h2] at hi
        exact add_left_cancel hi
      have hcons := congrArg (householderVec u) hQ
      rw [householderVec_involutive hu hu0, householderVec_involutive hu hu0] at hcons
      simpa using congrFun hcons j.succ
  have hsurj : Set.SurjOn (bpCoordMap (n := n)) Sdom Timg := by
    intro Z hZ
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => Z j.succ k.succ - Z 0 k.succ
    let c : Fin n → ℝ := fun j => Z j.succ 0 - Z 0 0
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hZ
    let t : Fin n → ℝ := -(B⁻¹.mulVec c)
    let u := gnomonicUnit t
    have hu : vecDot u u = 1 := by simpa [u, vecDot, sq] using gnomonicUnit_norm_sq t
    have hu0 : 1 + u 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
    let p : ℝ := vecDot (Z 0) u
    have hBt : B.mulVec t = -c := by
      dsimp only [t]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_unit,
        Matrix.one_mulVec]
    have hdot_eq : ∀ i : Fin (n + 1), vecDot (Z i) u = p := fun i => by
      refine Fin.cases rfl (fun j => ?_) i
      have hdiff : vecDot (Z j.succ) u - vecDot (Z 0) u =
          (Real.sqrt (gnomonicDenom t))⁻¹ * (c j + (B.mulVec t) j) := by
        dsimp only [vecDot, u, gnomonicUnit, c, B, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
        simp only [Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul, mul_one]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.of_apply]; ring
      rw [hBt, Pi.neg_apply, add_neg_cancel, mul_zero] at hdiff
      linarith
    let w : Fin (n + 1) → Fin (n + 1) → ℝ := fun i => householderVec u (Z i - p • u)
    have hw0 : ∀ i : Fin (n + 1), w i 0 = 0 := fun i => by
      let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
      have h0 : w i 0 = vecDot (householderVec u (Z i - p • u)) e0 := by
        dsimp only [w, vecDot, e0]; rw [Finset.sum_eq_single 0]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [h0, householderVec_symm_dot, householderVec_e0 hu hu0]
      have hexp : vecDot (Z i - p • u) (-u) = -(vecDot (Z i) u - p * vecDot u u) := by
        dsimp only [vecDot]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hexp, hdot_eq i, hu, mul_one, sub_self, neg_zero]
    let X : Fin (n + 1) → Fin (n + 1) → ℝ := fun i a =>
      Fin.cases (Fin.cases p t i) (fun j => w i j.succ) a
    have hbpX : bpCoordMap X = Z := by
      ext i a
      have htX : (fun j : Fin n => X j.succ 0) = t := by ext j; simp [X]
      have hpX : X 0 0 = p := by simp [X]
      have hconsX : Fin.cons (0 : ℝ) (fun j : Fin n => X i j.succ) = w i := by
        ext b; refine Fin.cases (by simp [hw0 i]) (fun j => by simp [X]) b
      change X 0 0 * gnomonicUnit (fun j => X j.succ 0) a +
          householderVec (gnomonicUnit (fun j => X j.succ 0))
            (Fin.cons 0 (fun j => X i j.succ)) a = Z i a
      rw [hpX, htX, hconsX]
      dsimp only [w]
      rw [householderVec_involutive hu hu0]
      simp [u]
    refine ⟨X, ?_, hbpX⟩
    change (simplexEdgeMatrix (fun i j => X i j.succ)).det ≠ 0
    intro hdet0
    obtain ⟨α, hα_ne, hα_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hB_α : Bᵀ.mulVec α = 0 := by
      ext k
      have hsum_w : ∑ j : Fin n, α j • (w j.succ - w 0) = 0 := by
        ext a; refine Fin.cases (by simp [hw0]) (fun m => ?_) a
        have hm := congrFun hα_mul m
        simpa [Matrix.mulVec, dotProduct, simplexEdgeMatrix_apply, X, mul_comm] using hm
      have hsum_Z : ∑ j : Fin n, α j • (Z j.succ - Z 0) = 0 := by
        have h1 : ∀ j : Fin n, Z j.succ - Z 0 = householderVec u (w j.succ - w 0) := fun j => by
          have hwj : householderVec u (w j.succ) = Z j.succ - p • u :=
            householderVec_involutive hu hu0 _
          have hw0' : householderVec u (w 0) = Z 0 - p • u :=
            householderVec_involutive hu hu0 _
          ext a
          have hlin : householderVec u (w j.succ - w 0) a =
              householderVec u (w j.succ) a - householderVec u (w 0) a := by
            dsimp only [householderVec, vecDot]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
            ring
          rw [hlin, hwj, hw0']; simp
        have hQ0 : householderVec u 0 = 0 := by ext a; simp [householderVec, vecDot]
        let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
        let Qlin : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
          { toFun := householderVec u
            map_add' := fun x₁ x₂ => by
              ext a
              change (x₁ a + x₂ a) -
                  (∑ k, (x₁ k + x₂ k) * (u + e0) k) / (1 + u 0) * (u + e0) a =
                (x₁ a - (∑ k, x₁ k * (u + e0) k) / (1 + u 0) * (u + e0) a) +
                (x₂ a - (∑ k, x₂ k * (u + e0) k) / (1 + u 0) * (u + e0) a)
              simp only [add_mul, Finset.sum_add_distrib]; ring
            map_smul' := fun c x => by
              ext a
              change (c * x a) -
                  (∑ k, (c * x k) * (u + e0) k) / (1 + u 0) * (u + e0) a =
                c * (x a - (∑ k, x k * (u + e0) k) / (1 + u 0) * (u + e0) a)
              simp only [mul_assoc, ← Finset.mul_sum]; ring }
        have hlin_sum : ∑ j : Fin n, α j • householderVec u (w j.succ - w 0) =
            householderVec u (∑ j : Fin n, α j • (w j.succ - w 0)) := by
          change ∑ j : Fin n, α j • Qlin (w j.succ - w 0) =
            Qlin (∑ j : Fin n, α j • (w j.succ - w 0))
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => (Qlin.map_smul _ _).symm
        simp_rw [h1]
        rw [hlin_sum, hsum_w, hQ0]
      have hk := congrFun hsum_Z k.succ
      simpa [Matrix.mulVec, dotProduct, B, Matrix.transpose_apply, Finset.sum_apply,
        mul_comm] using hk
    have hBT_unit : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hB_unit
    have h1 := congrArg (Bᵀ⁻¹).mulVec hB_α
    exact hα_ne (by simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit] using h1)
  exact ⟨hmem, hinj, hsurj⟩

/-! ### 3. Affine Blaschke–Petkantschin Formula for Hyperplanes -/

private lemma lintegral_bpCoordMap_eq {n : ℕ}
    (F : (Fin (n + 1) → Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ Z : Fin (n + 1) → Fin (n + 1) → ℝ, F Z =
      ∫⁻ X : Fin (n + 1) → Fin (n + 1) → ℝ,
        ENNReal.ofReal ((gnomonicDenom (fun j => X j.succ 0)) ^ (-((n + 1 : ℝ) / 2))) *
          (ENNReal.ofReal |(simplexEdgeMatrix (fun i j => X i j.succ)).det| *
            F (bpCoordMap X)) := by
  let M := Fin (n + 1) → Fin (n + 1) → ℝ
  let Sdom : Set M := {X | (simplexEdgeMatrix (fun i j => X i j.succ)).det ≠ 0}
  let Timg : Set M := {Z | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det ≠ 0}
  have hSdom_meas : MeasurableSet Sdom := by
    have hcont : Continuous (fun X : M => (simplexEdgeMatrix (fun i j => X i j.succ)).det) := by
      simp_rw [Matrix.det_apply']
      refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      exact ((continuous_apply (σ i).succ).comp (continuous_apply i.succ)).sub
        ((continuous_apply (σ i).succ).comp (continuous_apply 0))
    exact (isClosed_eq hcont continuous_const).measurableSet.compl
  have hbij : Set.BijOn (bpCoordMap (n := n)) Sdom Timg := bpCoordMap_bijOn n
  have hTimg_ae : (volume : Measure M) Timgᶜ = 0 := by
    have hcompl : Timgᶜ =
        {Z : M | (Matrix.of fun j k : Fin n => Z j.succ k.succ - Z 0 k.succ).det = 0} := by
      ext Z; simp [Timg]
    rw [hcompl]
    exact volume_bpImg_compl n
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.mpr hTimg_ae), ← hbij.image_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSdom_meas
    (fun X _ => (differentiableAt_bpCoordMap X).hasFDerivAt.hasFDerivWithinAt) hbij.injOn F]
  have hsimp : ∀ X : M,
      ENNReal.ofReal |(fderiv ℝ (bpCoordMap (n := n)) X).det| * F (bpCoordMap X) =
        ENNReal.ofReal ((gnomonicDenom (fun j => X j.succ 0)) ^ (-((n + 1 : ℝ) / 2))) *
          (ENNReal.ofReal |(simplexEdgeMatrix (fun i j => X i j.succ)).det| *
            F (bpCoordMap X)) := fun X => by
    rw [abs_det_fderiv_bpCoordMap,
      ENNReal.ofReal_mul (Real.rpow_nonneg (gnomonicDenom_pos _).le _), mul_assoc]
  rw [setLIntegral_congr_fun hSdom_meas fun X _ => hsimp X, ← lintegral_indicator hSdom_meas]
  congr 1; ext X
  by_cases hX : X ∈ Sdom
  · simp [hX]
  · have h0 : (simplexEdgeMatrix (fun i j => X i j.succ)).det = 0 := not_not.mp hX
    simp [hX, h0]

private lemma measurable_bpHyperplaneInner {n : ℕ}
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ×
        (Fin (n + 1) → Fin n → ℝ) =>
      ENNReal.ofReal |(simplexEdgeMatrix q.2.2).det| * f (bpHyperplaneMap q.1 q.2.1 q.2.2)) := by
  have hdet : Continuous (fun y : Fin (n + 1) → Fin n → ℝ => |(simplexEdgeMatrix y).det|) := by
    refine continuous_abs.comp ?_
    simp_rw [Matrix.det_apply']
    refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
    refine continuous_finsetProd Finset.univ fun i _ => ?_
    exact ((continuous_apply (σ i)).comp (continuous_apply i.succ)).sub
      ((continuous_apply (σ i)).comp (continuous_apply 0))
  exact (ENNReal.measurable_ofReal.comp
    (hdet.measurable.comp (measurable_snd.comp measurable_snd))).mul
    (hf.comp measurable_bpHyperplaneMap)

private lemma lintegral_prod_mul_swap {n : ℕ}
    {w : (Fin n → ℝ) → ℝ≥0∞} (hw : Measurable w)
    {G : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ), w q.1.2 * G q =
      ∫⁻ t : Fin n → ℝ, w t * ∫⁻ p : ℝ, ∫⁻ y : Fin (n + 1) → Fin n → ℝ, G ((p, t), y) := by
  have hmeas_q : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ) =>
      w q.1.2 * G q) := (hw.comp (measurable_snd.comp measurable_fst)).mul hG
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_q.aemeasurable]
  have hinner : ∀ pt : ℝ × (Fin n → ℝ),
      ∫⁻ y : Fin (n + 1) → Fin n → ℝ, w pt.2 * G (pt, y) =
        w pt.2 * ∫⁻ y : Fin (n + 1) → Fin n → ℝ, G (pt, y) := fun pt =>
    lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  rw [Measure.volume_eq_prod, lintegral_prod_symm]
  · refine lintegral_congr fun t => ?_
    dsimp only
    rw [lintegral_const_mul]
    have hcur : Measurable (fun q : ℝ × (Fin (n + 1) → Fin n → ℝ) => G ((q.1, t), q.2)) :=
      hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact hcur.lintegral_prod_right' (ν := volume)
  · exact ((hw.comp measurable_snd).mul (hG.lintegral_prod_right' (ν := volume))).aemeasurable

private noncomputable def bpFullEquiv (n : ℕ) :
    (Fin (n + 1) → Fin (n + 1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ) :=
  (colZeroSplitEquiv (n + 1) n).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).prodCongr
      (MeasurableEquiv.refl _))

private lemma volume_preserving_bpFullEquiv (n : ℕ) :
    MeasurePreserving (bpFullEquiv n) volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).prod
    (MeasurePreserving.id volume)).comp (volume_preserving_colZeroSplitEquiv (n + 1) n)

private lemma bpFullEquiv_symm_apply {n : ℕ} (p : ℝ) (t : Fin n → ℝ)
    (y : Fin (n + 1) → Fin n → ℝ) (i a : Fin (n + 1)) :
    (bpFullEquiv n).symm ((p, t), y) i a =
      (Fin.cons (α := fun _ => ℝ) ((Fin.cons (α := fun _ => ℝ) p t) i) (y i)) a := by
  change (Fin.insertNth (α := fun _ => ℝ) 0
    ((Fin.insertNth (α := fun _ => ℝ) 0 p t) i) (y i)) a =
    (Fin.cons (α := fun _ => ℝ) ((Fin.cons (α := fun _ => ℝ) p t) i) (y i)) a
  simp

private lemma bpFullEquiv_integrand {n : ℕ}
    (f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞)
    (q : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ)) :
    ENNReal.ofReal ((gnomonicDenom (fun j => (bpFullEquiv n).symm q j.succ 0)) ^
        (-((n + 1 : ℝ) / 2))) *
      (ENNReal.ofReal |(simplexEdgeMatrix (fun i j => (bpFullEquiv n).symm q i j.succ)).det| *
        f (fun i => WithLp.toLp 2 (bpCoordMap ((bpFullEquiv n).symm q) i))) =
    ENNReal.ofReal ((gnomonicDenom q.1.2) ^ (-((n + 1 : ℝ) / 2))) *
      (ENNReal.ofReal |(simplexEdgeMatrix q.2).det| *
        f (bpHyperplaneMap (gnomonicSphere q.1.2) q.1.1 q.2)) := by
  rcases q with ⟨⟨p, t⟩, y⟩
  have hX0 : (bpFullEquiv n).symm ((p, t), y) 0 0 = p := by
    rw [bpFullEquiv_symm_apply]; rfl
  have hXt : (fun j : Fin n => (bpFullEquiv n).symm ((p, t), y) j.succ 0) = t := by
    ext j; rw [bpFullEquiv_symm_apply]; rfl
  have hXy : (fun i j => (bpFullEquiv n).symm ((p, t), y) i j.succ) = y := by
    ext i j; rw [bpFullEquiv_symm_apply]; rfl
  have hXy_i : ∀ i : Fin (n + 1),
      (fun j : Fin n => (bpFullEquiv n).symm ((p, t), y) i j.succ) = y i :=
    fun i => congrFun hXy i
  have hbp : (fun i => WithLp.toLp 2 (bpCoordMap ((bpFullEquiv n).symm ((p, t), y)) i)) =
      bpHyperplaneMap (gnomonicSphere t) p y := by
    ext i a
    simp only [bpCoordMap, bpHyperplaneMap, hX0, hXt, hXy_i, gnomonicSphere, WithLp.ofLp_toLp,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hyperplaneEmbed_eq_of_pos (gnomonicUnit_zero_pos t)]
  simp only [hXt, hXy, hbp]

private lemma lintegral_bpCoordMap_eq_gnomonic {n : ℕ}
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X : Fin (n + 1) → Fin (n + 1) → ℝ,
        ENNReal.ofReal ((gnomonicDenom (fun j => X j.succ 0)) ^ (-((n + 1 : ℝ) / 2))) *
          (ENNReal.ofReal |(simplexEdgeMatrix (fun i j => X i j.succ)).det| *
            f (fun i => WithLp.toLp 2 (bpCoordMap X i))) =
      ∫⁻ t : Fin n → ℝ,
        ENNReal.ofReal ((gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2))) *
          (∫⁻ p : ℝ,
            ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
              ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                f (bpHyperplaneMap (gnomonicSphere t) p y)) := by
  have hmeas_inner := measurable_bpHyperplaneInner hf
  rw [← (volume_preserving_bpFullEquiv n).symm.lintegral_comp_emb
    (bpFullEquiv n).symm.measurableEmbedding]
  rw [lintegral_congr (bpFullEquiv_integrand f)]
  have hgnom_meas : Measurable (fun t : Fin n → ℝ =>
      ENNReal.ofReal ((gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.add (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply j).pow_const 2)).pow_const _)
  have hmap_pt : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ) =>
      (gnomonicSphere q.1.2, (q.1.1, q.2))) :=
    (measurable_gnomonicSphere.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmeas_q2 : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → Fin n → ℝ) =>
      ENNReal.ofReal |(simplexEdgeMatrix q.2).det| *
        f (bpHyperplaneMap (gnomonicSphere q.1.2) q.1.1 q.2)) := by
    convert hmeas_inner.comp hmap_pt using 1
    ext ⟨⟨p, t⟩, y⟩; rfl
  exact lintegral_prod_mul_swap hgnom_meas hmeas_q2

private lemma lintegral_affineBlaschkePetkantschin_upper {n : ℕ}
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hf : Measurable f) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    ∫⁻ x : Fin (n + 1) → E, f x =
      ∫⁻ u in {u : sphere (0 : E) 1 | 0 < (u.1 : E).ofLp 0},
        (∫⁻ p : ℝ,
          ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap u p y))
      ∂(volume : Measure E).toSphere := by
  intro E
  let M := Fin (n + 1) → Fin (n + 1) → ℝ
  let F : M → ℝ≥0∞ := fun Z => f (fun i => WithLp.toLp 2 (Z i))
  have htoM : ∫⁻ x : Fin (n + 1) → E, f x = ∫⁻ Z : M, F Z := by
    let eToLp : M ≃ᵐ (Fin (n + 1) → E) :=
      MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have hmp : MeasurePreserving eToLp volume volume :=
      volume_preserving_pi fun _ => PiLp.volume_preserving_toLp (Fin (n + 1))
    exact (hmp.lintegral_comp_emb eToLp.measurableEmbedding f).symm
  rw [htoM, lintegral_bpCoordMap_eq F, lintegral_bpCoordMap_eq_gnomonic hf]
  let H : sphere (0 : E) 1 → ℝ≥0∞ := fun u =>
    ∫⁻ p : ℝ, ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
      ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap u p y)
  have hmeas_inner := measurable_bpHyperplaneInner hf
  have hH_meas : Measurable H := by
    let eAssoc : (sphere (0 : E) 1 × ℝ) × (Fin (n + 1) → Fin n → ℝ) ≃ᵐ
        sphere (0 : E) 1 × ℝ × (Fin (n + 1) → Fin n → ℝ) :=
      MeasurableEquiv.prodAssoc
    have hcur : Measurable (fun r : (sphere (0 : E) 1 × ℝ) × (Fin (n + 1) → Fin n → ℝ) =>
        ENNReal.ofReal |(simplexEdgeMatrix r.2).det| * f (bpHyperplaneMap r.1.1 r.1.2 r.2)) := by
      convert hmeas_inner.comp eAssoc.measurable using 1
      ext ⟨⟨u, p⟩, y⟩; rfl
    have h1 : Measurable (fun q : sphere (0 : E) 1 × ℝ =>
        ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
          ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap q.1 q.2 y)) :=
      hcur.lintegral_prod_right' (ν := volume)
    exact h1.lintegral_prod_right' (ν := volume)
  exact (lintegral_toSphere_upperHemisphere_eq_gnomonic hH_meas).symm

/-- **Affine Blaschke–Petkantschin Formula for Hyperplanes:**
for any measurable `f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞`,
$$\int^-_{(\mathbb R^{n+1})^{n+1}} f(x)\,dx
  = \frac{1}{2} \int^-_{S^n} \int^-_{\mathbb R} \int^-_{(\mathbb R^n)^{n+1}}
    \mathrm{ofReal}\bigl|\det(\mathrm{edge}(y))\bigr|
      \cdot f\bigl(\mathrm{bpHyperplaneMap}\,u\,p\,y\bigr)\,dy\,dp\,d\sigma(u).$$ -/
theorem lintegral_affineBlaschkePetkantschin {n : ℕ}
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hf : Measurable f) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    ∫⁻ x : Fin (n + 1) → E, f x =
      (2 : ℝ≥0∞)⁻¹ *
        ∫⁻ u : sphere (0 : E) 1,
          (∫⁻ p : ℝ,
            ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
              ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap u p y))
        ∂(volume : Measure E).toSphere := by
  intro E
  let H : sphere (0 : E) 1 → ℝ≥0∞ := fun u =>
    ∫⁻ p : ℝ, ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
      ENNReal.ofReal |(simplexEdgeMatrix y).det| * f (bpHyperplaneMap u p y)
  rw [lintegral_affineBlaschkePetkantschin_upper hf]
  -- Double the upper hemisphere to the full sphere by antipodal symmetry `H(-u) = H(u)`.
  let Hpos : Set (sphere (0 : E) 1) := {u | 0 < (u.1 : E).ofLp 0}
  let Hneg : Set (sphere (0 : E) 1) := {u | (u.1 : E).ofLp 0 < 0}
  let Heq : Set (sphere (0 : E) 1) := {u | (u.1 : E).ofLp 0 = 0}
  have hHpos_m : MeasurableSet Hpos :=
    measurableSet_lt measurable_const
      ((EuclideanSpace.proj 0).continuous.measurable.comp measurable_subtype_coe)
  have hHneg_m : MeasurableSet Hneg :=
    measurableSet_lt ((EuclideanSpace.proj 0).continuous.measurable.comp measurable_subtype_coe)
      measurable_const
  have hHeq_m : MeasurableSet Heq :=
    measurableSet_eq_fun ((EuclideanSpace.proj 0).continuous.measurable.comp measurable_subtype_coe)
      measurable_const
  have hHeq_null : (volume : Measure E).toSphere Heq = 0 := by
    rw [Measure.toSphere_apply' volume hHeq_m]
    let W : Submodule ℝ E :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) : E →L[ℝ] ℝ).toLinearMap
    have hsub : Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E) 1 → E) '' Heq) ⊆ (W : Set E) := by
      rintro _ ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
      change (r • u.1).ofLp 0 = 0
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hu, mul_zero]
    have hWne : W ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ W := by rw [htop]; trivial
      change (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 0 at hmem
      simp at hmem
    have h0 : volume (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E) 1 → E) '' Heq)) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume W hWne)
    rw [h0, mul_zero]
  have hneg_mp : MeasurePreserving (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)))
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
    refine measurePreserving_sphereMap_toSphere volume (LinearIsometryEquiv.neg ℝ) ?_
    refine ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (LinearIsometryEquiv.neg ℝ).continuous.measurable hs]
    have hpre : (LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' s = (-1 : ℝ) • s := by ext x; simp
    rw [hpre, Measure.addHaar_smul]
    simp
  have hH_antipodal : ∀ u ∈ Hpos,
      H (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u) = H u := fun u hu => by
    dsimp only [H]
    have hneg_R : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := by
      refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (MeasurableEquiv.neg ℝ).measurable hs]
      have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' s = (-1 : ℝ) • s := by ext x; simp
      rw [hpre, Measure.addHaar_smul]
      simp
    rw [← hneg_R.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun p => ∫⁻ y : Fin (n + 1) → Fin n → ℝ,
        ENNReal.ofReal |(simplexEdgeMatrix y).det| *
          f (bpHyperplaneMap (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u) p y))]
    refine lintegral_congr fun p => lintegral_congr fun y => ?_
    congr 2
    ext i a
    have hneg_u : (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u).1.ofLp = -u.1.ofLp := by
      ext b; rw [sphereMap_coe]; rfl
    simp only [bpHyperplaneMap, hneg_u, WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, hyperplaneEmbed_neg_of_pos hu, MeasurableEquiv.neg_apply]
    ring
  have hHneg_eq : ∫⁻ u in Hneg, H u ∂(volume : Measure E).toSphere =
      ∫⁻ u in Hpos, H u ∂(volume : Measure E).toSphere := by
    have hpre : sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' Hneg = Hpos := by
      ext u
      change ((sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u).1 : E).ofLp 0 < 0 ↔
        0 < (u.1 : E).ofLp 0
      rw [sphereMap_coe]
      change -(u.1 : E).ofLp 0 < 0 ↔ 0 < (u.1 : E).ofLp 0
      exact neg_lt_zero
    rw [← lintegral_indicator hHneg_m, ← hneg_mp.lintegral_comp_emb
      (sphereMap (LinearIsometryEquiv.neg ℝ (E := E))).measurableEmbedding]
    have hcomp : ∀ u : sphere (0 : E) 1,
        Hneg.indicator H (sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u) =
          Hpos.indicator H u := fun u => by
      by_cases hu : u ∈ Hpos
      · have hu' : sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u ∈ Hneg := by
          rw [← hpre] at hu; exact hu
        rw [indicator_of_mem hu', indicator_of_mem hu, hH_antipodal u hu]
      · have hu' : sphereMap (LinearIsometryEquiv.neg ℝ (E := E)) u ∉ Hneg := by
          rw [← hpre] at hu; exact hu
        rw [indicator_of_notMem hu', indicator_of_notMem hu]
    simp_rw [hcomp]
    rw [lintegral_indicator hHpos_m]
  have hsplit : ∫⁻ u : sphere (0 : E) 1, H u ∂(volume : Measure E).toSphere =
      2 * ∫⁻ u in Hpos, H u ∂(volume : Measure E).toSphere := by
    have huniv : (Set.univ : Set (sphere (0 : E) 1)) = (Hpos ∪ Hneg) ∪ Heq := by
      ext u
      simp only [Set.mem_univ, Set.mem_union, Hpos, Hneg, Heq, Set.mem_ofPred_eq, true_iff]
      rcases lt_trichotomy ((u.1 : E).ofLp 0) 0 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    have hdisj1 : Disjoint Hpos Hneg :=
      Set.disjoint_left.mpr fun u h1 h2 =>
        lt_asymm (show 0 < (u.1 : E).ofLp 0 from h1) (show (u.1 : E).ofLp 0 < 0 from h2)
    have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := Set.disjoint_left.mpr fun u h1 h2 => by
      rcases h1 with h1 | h1
      · exact (show 0 < (u.1 : E).ofLp 0 from h1).ne' (show (u.1 : E).ofLp 0 = 0 from h2)
      · exact (show (u.1 : E).ofLp 0 < 0 from h1).ne (show (u.1 : E).ofLp 0 = 0 from h2)
    rw [← setLIntegral_univ, huniv, lintegral_union hHeq_m hdisj2,
      lintegral_union hHneg_m hdisj1, setLIntegral_measure_zero Heq H hHeq_null, add_zero,
      hHneg_eq, two_mul]
  rw [hsplit, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end

end ConvexGeom
