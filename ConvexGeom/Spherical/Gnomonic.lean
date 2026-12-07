/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Integration
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Gnomonic Upper-Hemisphere Chart and Smooth Householder Hyperplane Frame

This module develops the smooth gnomonic chart on the upper hemisphere `{u ∈ Sⁿ | u₀ > 0}`
together with the rational orthogonal Householder frame `Q_u` mapping `e₀ ↦ -u` and `e₀ᗮ ↦ uᗮ`:

1. **Gnomonic upper-hemisphere `toSphere` integration formula:**
   $$\int^-_{u \in S^n,\, u_0 > 0} h(u)\,d\sigma(u)
     = \int^-_{t : \mathrm{Fin}\,n \to \mathbb R}
       \mathrm{ofReal}\bigl((1 + \|t\|^2)^{-(n+1)/2}\bigr)
         \cdot h(\mathrm{gnomonicSphere}\,t)\,dt.$$
2. **Rational Householder reflection `householderVec` and hyperplane embedding `hyperplaneEmbed`:**
   even in `u` outside `{u | u₀ = 0}`, isometric on `ℝⁿ → uᗮ`, yielding the hyperplane
   parametrization `bpHyperplaneMap u p y i = p • u + hyperplaneEmbed u (y i)`.
3. **Differential geometry of the gnomonic chart:** exact Fréchet derivative `gnomonicDeriv` and
   Gram determinant `|(gnomonicFrameMat t).det| = (1 + ‖t‖²)^{-(n+1)/2}`.

## Main definitions

* `ConvexGeom.gnomonicDenom`, `ConvexGeom.gnomonicUnit`, `ConvexGeom.gnomonicSphere`.
* `ConvexGeom.vecDot`, `ConvexGeom.householderVec`, `ConvexGeom.hyperplaneEmbed`,
  `ConvexGeom.bpHyperplaneMap`.
* `ConvexGeom.gnomonicDeriv`, `ConvexGeom.gnomonicFrameMat`.

## Main statements

* `ConvexGeom.lintegral_toSphere_upperHemisphere_eq_gnomonic`: gnomonic `toSphere` formula.
* `ConvexGeom.norm_sq_bpHyperplaneMap`, `ConvexGeom.inner_bpHyperplaneMap_normal`: Pythagoras and
  normal projection on the hyperplane `H(u, p)`.
* `ConvexGeom.hasFDerivAt_gnomonicUnit`, `ConvexGeom.abs_det_gnomonicFrameMat`: derivative and
  frame determinant of the gnomonic parametrization.
-/

open MeasureTheory Set Finset Metric
open scoped RealInnerProductSpace ENNReal Matrix

namespace ConvexGeom

public section

/-! ### 1. Gnomonic Upper-Hemisphere Parametrization -/

/-- Squared Euclidean norm `1 + ∑ j, (t j)²` of `(1, t) ∈ ℝ^{n+1}`. -/
@[expose]
def gnomonicDenom {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  1 + ∑ j : Fin n, (t j) ^ 2

lemma one_le_gnomonicDenom {n : ℕ} (t : Fin n → ℝ) : 1 ≤ gnomonicDenom t := by
  have : 0 ≤ ∑ j : Fin n, (t j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (t j)
  dsimp only [gnomonicDenom]; linarith

lemma gnomonicDenom_pos {n : ℕ} (t : Fin n → ℝ) : 0 < gnomonicDenom t :=
  lt_of_lt_of_le zero_lt_one (one_le_gnomonicDenom t)

/-- Upper-hemisphere unit vector `u(t) = (1 + ‖t‖²)^{-1/2} (1, t)` in `Fin (n + 1) → ℝ`. -/
@[expose]
noncomputable def gnomonicUnit {n : ℕ} (t : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  (Real.sqrt (gnomonicDenom t))⁻¹ • Fin.cons (1 : ℝ) t

lemma gnomonicUnit_zero_pos {n : ℕ} (t : Fin n → ℝ) : 0 < gnomonicUnit t 0 := by
  simp only [gnomonicUnit, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (gnomonicDenom_pos t))

lemma gnomonicUnit_norm_sq {n : ℕ} (t : Fin n → ℝ) :
    ∑ i : Fin (n + 1), (gnomonicUnit t i) ^ 2 = 1 := by
  have hpos : 0 < gnomonicDenom t := gnomonicDenom_pos t
  simp only [gnomonicUnit, Fin.sum_univ_succ, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ,
    smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [show (Real.sqrt (gnomonicDenom t))⁻¹ ^ 2 * (1 ^ 2 + ∑ x : Fin n, t x ^ 2) =
      (Real.sqrt (gnomonicDenom t))⁻¹ ^ 2 * gnomonicDenom t by
        dsimp only [gnomonicDenom]; ring]
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Upper-hemisphere unit vector in `sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`. -/
@[expose]
noncomputable def gnomonicSphere {n : ℕ} (t : Fin n → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (gnomonicUnit t), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin (n + 1), ‖(WithLp.toLp 2 (gnomonicUnit t)).ofLp i‖ ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs] using gnomonicUnit_norm_sq t
    rw [hsq, Real.sqrt_one]⟩

lemma measurable_gnomonicSphere {n : ℕ} :
    Measurable (gnomonicSphere (n := n)) := by
  refine Measurable.subtype_mk ?_
  have hcont : Continuous (fun t : Fin n → ℝ => WithLp.toLp 2 (gnomonicUnit t)) := by
    refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    have hden : Continuous (gnomonicDenom (n := n)) :=
      continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).pow 2)
    have hinv : Continuous (fun t : Fin n → ℝ => (Real.sqrt (gnomonicDenom t))⁻¹) :=
      (Real.continuous_sqrt.comp hden).inv₀ fun t => (Real.sqrt_pos.mpr (gnomonicDenom_pos t)).ne'
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [gnomonicUnit] using hinv
    · change Continuous fun t : Fin n → ℝ => (Real.sqrt (gnomonicDenom t))⁻¹ * t j
      exact hinv.mul (continuous_apply j)
  exact hcont.measurable

/-! ### 2. Rational Householder Frame and Hyperplane Embedding -/

/-- Standard Euclidean dot product on `Fin m → ℝ`. -/
@[expose]
def vecDot {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i : Fin m, x i * y i

/-- Rational Householder reflection sending `e₀ ↦ -u` and `e₀ᗮ` isometrically onto `uᗮ`, defined
smoothly for all `u : Fin (n + 1) → ℝ` with `1 + u 0 ≠ 0`:
`householderVec u x = x - ((x 0 + ⟪x, u⟫) / (1 + u 0)) • (u + e₀)`. -/
@[expose]
noncomputable def householderVec {n : ℕ} (u x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  let v : Fin (n + 1) → ℝ := u + Pi.single 0 (1 : ℝ)
  x - (vecDot x v / (1 + u 0)) • v

lemma householderVec_dot_eq {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (hu0 : 1 + u 0 ≠ 0) (x y : Fin (n + 1) → ℝ) :
    vecDot (householderVec u x) (householderVec u y) = vecDot x y := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  let v : Fin (n + 1) → ℝ := u + e0
  have hvv : vecDot v v = 2 * (1 + u 0) := by
    have h1 : vecDot u e0 = u 0 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have h2 : vecDot e0 e0 = 1 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hexp : vecDot v v = vecDot u u + 2 * vecDot u e0 + vecDot e0 e0 := by
      dsimp only [vecDot, v]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [hexp, hu, h1, h2]; ring
  set α := vecDot x v / (1 + u 0)
  set β := vecDot y v / (1 + u 0)
  have hexp : vecDot (x - α • v) (y - β • v) =
      vecDot x y - α * vecDot y v - β * vecDot x v + α * β * vecDot v v := by
    dsimp only [vecDot]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  change vecDot (x - α • v) (y - β • v) = vecDot x y
  rw [hexp, hvv]
  dsimp only [α, β]
  field_simp [hu0]
  ring

lemma householderVec_involutive {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (hu0 : 1 + u 0 ≠ 0) (x : Fin (n + 1) → ℝ) :
    householderVec u (householderVec u x) = x := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  let v : Fin (n + 1) → ℝ := u + e0
  have hvv : vecDot v v = 2 * (1 + u 0) := by
    have h1 : vecDot u e0 = u 0 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have h2 : vecDot e0 e0 = 1 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hexp : vecDot v v = vecDot u u + 2 * vecDot u e0 + vecDot e0 e0 := by
      dsimp only [vecDot, v]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [hexp, hu, h1, h2]; ring
  have hdot : vecDot (x - (vecDot x v / (1 + u 0)) • v) v = -vecDot x v := by
    have hlin : vecDot (x - (vecDot x v / (1 + u 0)) • v) v =
        vecDot x v - (vecDot x v / (1 + u 0)) * vecDot v v := by
      dsimp only [vecDot]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hvv]; field_simp [hu0]; ring
  ext i
  change (x - (vecDot x v / (1 + u 0)) • v) i -
      (vecDot (x - (vecDot x v / (1 + u 0)) • v) v / (1 + u 0)) * v i = x i
  rw [hdot]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma householderVec_unit {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (hu0 : 1 + u 0 ≠ 0) :
    householderVec u u = -(Pi.single (0 : Fin (n + 1)) (1 : ℝ)) := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  let v : Fin (n + 1) → ℝ := u + e0
  have huv : vecDot u v = 1 + u 0 := by
    have h1 : vecDot u e0 = u 0 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hexp : vecDot u v = vecDot u u + vecDot u e0 := by
      dsimp only [vecDot, v]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [hexp, hu, h1]
  ext i
  change u i - (vecDot u v / (1 + u 0)) * v i = -(e0 i)
  rw [huv, div_self hu0, one_mul]
  simp [v]

lemma householderVec_e0 {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (hu0 : 1 + u 0 ≠ 0) :
    householderVec u (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) = -u := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  have h := congrArg (householderVec u) (householderVec_unit hu hu0)
  rw [householderVec_involutive hu hu0] at h
  have hneg : householderVec u (-e0) = -householderVec u e0 := by
    ext i; dsimp only [householderVec, vecDot]
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  change u = householderVec u (-e0) at h
  rw [hneg] at h
  ext i; have hi := congrFun h i; simp only [Pi.neg_apply] at hi ⊢; linarith

lemma householderVec_symm_dot {n : ℕ} (u x y : Fin (n + 1) → ℝ) :
    vecDot (householderVec u x) y = vecDot x (householderVec u y) := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  let v : Fin (n + 1) → ℝ := u + e0
  have hL : vecDot (x - (vecDot x v / (1 + u 0)) • v) y =
      vecDot x y - (vecDot x v / (1 + u 0)) * vecDot v y := by
    dsimp only [vecDot]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : vecDot x (y - (vecDot y v / (1 + u 0)) • v) =
      vecDot x y - (vecDot y v / (1 + u 0)) * vecDot x v := by
    dsimp only [vecDot]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcomm : vecDot v y = vecDot y v := Finset.sum_congr rfl fun i _ => mul_comm _ _
  change vecDot (x - (vecDot x v / (1 + u 0)) • v) y = vecDot x (y - (vecDot y v / (1 + u 0)) • v)
  rw [hL, hR, hcomm]; ring

lemma dot_householderVec_cons_zero {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (hu0 : 1 + u 0 ≠ 0) (y : Fin n → ℝ) :
    vecDot (householderVec u (Fin.cons 0 y)) u = 0 := by
  rw [householderVec_symm_dot, householderVec_unit hu hu0]
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  change vecDot (Fin.cons 0 y) (-e0) = 0
  dsimp only [vecDot]
  rw [Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, y i * e0 i.succ = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [e0]
  simp [hrest]

/-- Orthogonal embedding `ℝⁿ → uᗮ ⊂ ℝⁿ⁺¹`, even in `u` outside `{u | u 0 = 0}`: uses
`householderVec u` when `0 ≤ u 0` and `householderVec (-u)` when `u 0 < 0`. -/
@[expose]
noncomputable def hyperplaneEmbed {n : ℕ} (u : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    Fin (n + 1) → ℝ :=
  if 0 ≤ u 0 then householderVec u (Fin.cons 0 y)
  else householderVec (-u) (Fin.cons 0 y)

lemma hyperplaneEmbed_eq_of_pos {n : ℕ} {u : Fin (n + 1) → ℝ} (hu0 : 0 < u 0) (y : Fin n → ℝ) :
    hyperplaneEmbed u y = householderVec u (Fin.cons 0 y) := by
  simp [hyperplaneEmbed, hu0.le]

lemma hyperplaneEmbed_neg_of_pos {n : ℕ} {u : Fin (n + 1) → ℝ} (hu0 : 0 < u 0) (y : Fin n → ℝ) :
    hyperplaneEmbed (-u) y = hyperplaneEmbed u y := by
  have hnot : ¬ (0 ≤ (-u) 0) := by simp [hu0]
  simp only [hyperplaneEmbed, hnot, hu0.le, ↓reduceIte, neg_neg]

lemma hyperplaneEmbed_dot_eq {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (y₁ y₂ : Fin n → ℝ) :
    vecDot (hyperplaneEmbed u y₁) (hyperplaneEmbed u y₂) = vecDot y₁ y₂ := by
  have hcons : vecDot (Fin.cons (0 : ℝ) y₁) (Fin.cons (0 : ℝ) y₂) = vecDot y₁ y₂ := by
    simp [vecDot, Fin.sum_univ_succ]
  dsimp only [hyperplaneEmbed]
  split_ifs with h0
  · rw [householderVec_dot_eq hu (by linarith), hcons]
  · have hu_neg : vecDot (-u) (-u) = 1 := by simpa [vecDot] using hu
    have h0' : u 0 < 0 := lt_of_not_ge h0
    rw [householderVec_dot_eq hu_neg (by simp; linarith), hcons]

lemma dot_hyperplaneEmbed_eq_zero {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : vecDot u u = 1)
    (y : Fin n → ℝ) :
    vecDot (hyperplaneEmbed u y) u = 0 := by
  dsimp only [hyperplaneEmbed]
  split_ifs with h0
  · exact dot_householderVec_cons_zero hu (by linarith) y
  · have hu_neg : vecDot (-u) (-u) = 1 := by simpa [vecDot] using hu
    have h0' : u 0 < 0 := lt_of_not_ge h0
    have h := dot_householderVec_cons_zero hu_neg (by simp; linarith) y
    have hneg : vecDot (householderVec (-u) (Fin.cons 0 y)) (-u) =
        -vecDot (householderVec (-u) (Fin.cons 0 y)) u := by
      simp [vecDot, Finset.sum_neg_distrib]
    linarith

/-- Hyperplane parametrization `(u, p, y) ↦ (p • u + hyperplaneEmbed u (y i))` in
`Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose]
noncomputable def bpHyperplaneMap {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : ℝ)
    (y : Fin (n + 1) → Fin n → ℝ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun i => WithLp.toLp 2 (p • u.1.ofLp + hyperplaneEmbed u.1.ofLp (y i))

/-- Pythagoras on the hyperplane `H(u, p)`: `‖bpHyperplaneMap u p y i‖² = p² + ‖y i‖²`. -/
lemma norm_sq_bpHyperplaneMap {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : ℝ)
    (y : Fin (n + 1) → Fin n → ℝ) (i : Fin (n + 1)) :
    ‖bpHyperplaneMap u p y i‖ ^ 2 = p ^ 2 + ∑ j : Fin n, (y i j) ^ 2 := by
  have hu : vecDot u.1.ofLp u.1.ofLp = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [vecDot, sq, Real.norm_eq_abs, sq_abs] using h2
  have hperp := dot_hyperplaneEmbed_eq_zero hu (y i)
  have hnorm_y := hyperplaneEmbed_dot_eq hu (y i) (y i)
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin (n + 1), ‖(bpHyperplaneMap u p y i).ofLp k‖ ^ 2 =
      p ^ 2 * vecDot u.1.ofLp u.1.ofLp + 2 * p * vecDot (hyperplaneEmbed u.1.ofLp (y i)) u.1.ofLp +
        vecDot (hyperplaneEmbed u.1.ofLp (y i)) (hyperplaneEmbed u.1.ofLp (y i)) := by
    dsimp only [bpHyperplaneMap, vecDot]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hu, hperp, hnorm_y]
  simp only [vecDot, sq, mul_one, mul_zero, add_zero]

/-- Inner product of `bpHyperplaneMap u p y i` with the normal `u` equals `p`. -/
lemma inner_bpHyperplaneMap_normal {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : ℝ)
    (y : Fin (n + 1) → Fin n → ℝ) (i : Fin (n + 1)) :
    ⟪bpHyperplaneMap u p y i, u.1⟫ = p := by
  have hu : vecDot u.1.ofLp u.1.ofLp = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [vecDot, sq, Real.norm_eq_abs, sq_abs] using h2
  have hperp := dot_hyperplaneEmbed_eq_zero hu (y i)
  rw [PiLp.inner_apply]
  have hsum : ∑ k : Fin (n + 1), ⟪(bpHyperplaneMap u p y i).ofLp k, u.1.ofLp k⟫ =
      p * vecDot u.1.ofLp u.1.ofLp + vecDot (hyperplaneEmbed u.1.ofLp (y i)) u.1.ofLp := by
    dsimp only [bpHyperplaneMap, vecDot]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hu, hperp, mul_one, add_zero]

lemma measurable_householderVec {n : ℕ} :
    Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => householderVec p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  dsimp only [householderVec, vecDot]
  fun_prop

lemma measurable_bpHyperplaneMap {n : ℕ} :
    Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ×
        (Fin (n + 1) → Fin n → ℝ) => bpHyperplaneMap q.1 q.2.1 q.2.2) := by
  have hEmb : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => hyperplaneEmbed p.1 p.2) := by
    have hcons : Measurable (fun y : Fin n → ℝ => (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ)) :=
      Measurable.of_eval fun i =>
        Fin.cases measurable_const (fun j => measurable_pi_apply j) i
    have h1 : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
        householderVec p.1 (Fin.cons 0 p.2)) :=
      measurable_householderVec.comp (measurable_fst.prodMk (hcons.comp measurable_snd))
    have h2 : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
        householderVec (-p.1) (Fin.cons 0 p.2)) :=
      measurable_householderVec.comp (measurable_fst.neg.prodMk (hcons.comp measurable_snd))
    exact Measurable.ite
      (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_fst)) h1 h2
  refine Measurable.of_eval fun i => ?_
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable.comp ?_
  have hu : Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ×
      (Fin (n + 1) → Fin n → ℝ) => q.1.1.ofLp) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  have hp : Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ×
      (Fin (n + 1) → Fin n → ℝ) => q.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ×
      (Fin (n + 1) → Fin n → ℝ) => q.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact (hp.smul hu).add (hEmb.comp (hu.prodMk hy))

/-! ### 3. Gnomonic Upper-Hemisphere `toSphere` Integration Formula -/

/-- **Gnomonic Upper-Hemisphere Integration Formula:**
for any measurable `h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ≥0∞`,
$$\int^-_{u \in S^n,\, u_0 > 0} h(u)\,d\sigma(u)
  = \int^-_{t : \mathrm{Fin}\,n \to \mathbb R}
    \mathrm{ofReal}\bigl((1 + \|t\|^2)^{-(n+1)/2}\bigr)
      \cdot h(\mathrm{gnomonicSphere}\,t)\,dt.$$ -/
theorem lintegral_toSphere_upperHemisphere_eq_gnomonic {n : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ≥0∞} (hh : Measurable h) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    ∫⁻ u in {u : sphere (0 : E) 1 | 0 < (u.1 : E).ofLp 0}, h u ∂(volume : Measure E).toSphere =
      ∫⁻ t : Fin n → ℝ,
        ENNReal.ofReal ((gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2))) * h (gnomonicSphere t) := by
  intro E
  -- Compare `∫⁻ z in {z | 0 < z 0 ∧ ‖z‖ ≤ 1}, h(z / ‖z‖) dz` via polar coords and `φ(s, t)`.
  let U : Set (Fin (n + 1) → ℝ) := {z | 0 < z 0}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const (measurable_pi_apply 0)
  let g : E → ℝ≥0∞ := fun z =>
    if hz : 0 < z.ofLp 0 ∧ ‖z‖ ≤ 1 then
      have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
      h ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
          inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']⟩
    else 0
  have hmeas_g : Measurable g := by
    let S : Set E := {z : E | 0 < z.ofLp 0 ∧ ‖z‖ ≤ 1}
    have hcond : MeasurableSet S :=
      (measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    let f0 : ({(0 : E)}ᶜ : Set E) → ℝ≥0∞ := fun z =>
      h ⟨‖z.1‖⁻¹ • z.1, by
        have hne : z.1 ≠ 0 := z.2
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
          inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']⟩
    have hf0 : Measurable f0 :=
      hh.comp (Measurable.subtype_mk
        ((continuous_norm.measurable.comp measurable_subtype_coe).inv.smul
          measurable_subtype_coe))
    have hnorm_meas : Measurable (fun z : E =>
        if hz : z ∈ ({(0 : E)}ᶜ : Set E) then f0 ⟨z, hz⟩ else 0) :=
      Measurable.dite hf0 measurable_const (measurableSet_singleton (0 : E)).compl
    have hge : g = S.indicator (fun z : E =>
        if hz : z ∈ ({(0 : E)}ᶜ : Set E) then f0 ⟨z, hz⟩ else 0) := by
      ext z
      by_cases hz : 0 < z.ofLp 0 ∧ ‖z‖ ≤ 1
      · have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
        simp [g, S, f0, hz, hne]
      · simp [g, S, hz]
    rw [hge]; exact hnorm_meas.indicator hcond
  -- 1. Evaluate `∫⁻ z : E, g z` via polar coordinates.
  have hpolar : ∫⁻ z : E, g z =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
        ∫⁻ u in {u : sphere (0 : E) 1 | 0 < (u.1 : E).ofLp 0},
          h u ∂(volume : Measure E).toSphere := by
    have hcompl : ∫⁻ z : E, g z =
        ∫⁻ z : ({(0 : E)}ᶜ : Set E), g z.1 ∂(volume.comap Subtype.val) := by
      symm
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl,
        restrict_compl_singleton]
    rw [hcompl]
    have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
    have hdim : Module.finrank ℝ E - 1 = n := by simp [E]
    have hcomp := hmp.lintegral_comp_emb hemb
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g ((homeomorphUnitSphereProd E).symm p).1)
    simp only [Homeomorph.symm_apply_apply] at hcomp
    rw [hcomp, hdim, lintegral_prod]
    swap
    · exact (hmeas_g.comp (measurable_subtype_coe.comp
        (homeomorphUnitSphereProd E).symm.continuous.measurable)).aemeasurable
    have hinner : ∀ u : sphere (0 : E) 1,
        ∫⁻ r : Ioi (0 : ℝ), g ((homeomorphUnitSphereProd E).symm (u, r)).1
            ∂Measure.volumeIoiPow n =
          if 0 < (u.1 : E).ofLp 0 then ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * h u else 0 := by
      intro u
      have hu1 : ‖(u.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have heval : ∀ r : Ioi (0 : ℝ),
          g ((homeomorphUnitSphereProd E).symm (u, r)).1 =
            if 0 < (u.1 : E).ofLp 0 ∧ r.1 ≤ 1 then h u else 0 := fun r => by
        have hcoe : ((homeomorphUnitSphereProd E).symm (u, r)).1 = r.1 • u.1 := rfl
        have hnorm : ‖r.1 • (u.1 : E)‖ = r.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu1, mul_one]
        have h0iff : 0 < (r.1 • (u.1 : E)).ofLp 0 ↔ 0 < (u.1 : E).ofLp 0 := by
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_pos_iff_of_pos_left r.2
        simp only [g, hcoe, hnorm, h0iff]
        split_ifs with hcond
        · congr 1
          apply Subtype.ext
          change (r.1)⁻¹ • (r.1 • (u.1 : E)) = u.1
          rw [smul_smul, inv_mul_cancel₀ r.2.ne', one_smul]
        · rfl
      simp_rw [heval]
      split_ifs with hu_pos
      · have hset : (fun r : Ioi (0 : ℝ) => if 0 < (u.1 : E).ofLp 0 ∧ r.1 ≤ 1 then h u else 0) =
            (Set.Iic (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))).indicator (fun _ => h u) := by
          ext r
          by_cases hr : r.1 ≤ 1
          · have hmem : r ∈ Set.Iic (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hr
            rw [indicator_of_mem hmem]
            simp [hu_pos, hr]
          · have hnot : r ∉ Set.Iic (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hr
            rw [indicator_of_notMem hnot]
            simp [hr]
        rw [hset, lintegral_indicator measurableSet_Iic, lintegral_const,
          Measure.restrict_apply_univ]
        have hIic : Measure.volumeIoiPow n (Set.Iic (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))) =
            ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
          have hIio := Measure.volumeIoiPow_apply_Iio n (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))
          have hsing : Measure.volumeIoiPow n {(⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))} = 0 := by
            rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
            have h0 : (volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
                {(⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))} = 0 := by
              rw [Measure.comap_apply _ Subtype.val_injective
                (fun s hs => measurableSet_Ioi.subtype_image hs) _ (measurableSet_singleton _)]
              simp
            rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
          have hunion : Set.Iic (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) =
              Set.Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) ∪ {(⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))} := by
            ext x; simp [le_iff_lt_or_eq]
          rw [hunion, measure_union (by simp) (measurableSet_singleton _), hsing, add_zero, hIio]
          simp
        rw [hIic, mul_comm]
      · simp [hu_pos]
    simp_rw [hinner]
    have hmeas_H : MeasurableSet {u : sphere (0 : E) 1 | 0 < (u.1 : E).ofLp 0} :=
      measurableSet_lt measurable_const
        ((EuclideanSpace.proj 0).continuous.measurable.comp measurable_subtype_coe)
    have hind : (fun u : sphere (0 : E) 1 =>
        if 0 < (u.1 : E).ofLp 0 then ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * h u else 0) =
        {u : sphere (0 : E) 1 | 0 < (u.1 : E).ofLp 0}.indicator
          (fun u => ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * h u) := by
      ext u; by_cases hu : 0 < (u.1 : E).ofLp 0 <;> simp [hu]
    rw [hind, lintegral_indicator hmeas_H, lintegral_const_mul _ hh]
  -- 2. Evaluate `∫⁻ z : E, g z` via the diffeomorphism `φ(s, t) = (s, s • t)` on `U`.
  have hgnom : ∫⁻ z : E, g z =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
        ∫⁻ t : Fin n → ℝ,
          ENNReal.ofReal ((gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2))) * h (gnomonicSphere t) := by
    let g' : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z => g (WithLp.toLp 2 z)
    have hmeas_g' : Measurable g' :=
      hmeas_g.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable
    have htoLp : ∫⁻ z : E, g z = ∫⁻ z : Fin (n + 1) → ℝ, g' z := by
      have hmp := PiLp.volume_preserving_toLp (Fin (n + 1))
      exact (hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
        g).symm
    rw [htoLp]
    have hU_supp : ∫⁻ z : Fin (n + 1) → ℝ, g' z = ∫⁻ z in U, g' z := by
      rw [← lintegral_indicator hU_meas]
      congr 1; ext z
      by_cases hz : 0 < z 0
      · simp [U, hz]
      · simp [U, g', g, hz]
    rw [hU_supp]
    let φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun z => Fin.cons (z 0) (fun j => z 0 * z j.succ)
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun i => Fin.cases (continuous_apply 0)
        (fun j => (continuous_apply 0).mul (continuous_apply j.succ)) i
    have hφ_img : φ '' U = U := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [U, φ] using hz
      · intro hy
        refine ⟨Fin.cons (y 0) (fun j => (y 0)⁻¹ * y j.succ), by simpa [U] using hy, ?_⟩
        ext i; refine Fin.cases (by simp [φ]) (fun j => ?_) i
        have hy0 : y 0 ≠ 0 := ne_of_gt hy
        simp [φ, ← mul_assoc, mul_inv_cancel₀ hy0]
    have hφ_inj : Set.InjOn φ U := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h0 : z₁ 0 = z₂ 0 := by simpa [φ] using congrFun hEq 0
      ext i; refine Fin.cases h0 (fun j => ?_) i
      have hj : z₁ 0 * z₁ j.succ = z₂ 0 * z₂ j.succ := by simpa [φ] using congrFun hEq j.succ
      rw [h0] at hj
      exact mul_left_cancel₀ (ne_of_gt hz₂) hj
    let P : Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i
    let φ' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      fun z => ContinuousLinearMap.pi fun i =>
        Fin.cases (P 0) (fun j => z j.succ • P 0 + z 0 • P j.succ) i
    have hφ_deriv : ∀ z ∈ U, HasFDerivWithinAt φ (φ' z) U z := fun z _ => by
      refine (hasFDerivAt_pi.mpr fun i => ?_).hasFDerivWithinAt
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (P 0).hasFDerivAt
      · have hmul : HasFDerivAt (fun w : Fin (n + 1) → ℝ => w 0 * w j.succ)
            (z 0 • P j.succ + z j.succ • P 0) z :=
          (P 0).hasFDerivAt.mul (P j.succ).hasFDerivAt
        simpa [φ, φ', add_comm] using hmul
    have hφ_det : ∀ z ∈ U, |(φ' z).det| = (z 0) ^ n := fun z hz => by
      change |LinearMap.det (φ' z : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))| = (z 0) ^ n
      rw [← LinearMap.det_toMatrix']
      let M := LinearMap.toMatrix' (φ' z : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
      have htri : M.IsLowerTriangular := by
        intro i k hik
        change i < k at hik
        have hk0 : (0 : Fin (n + 1)) ≠ k := by
          intro h0; subst h0; exact not_lt_zero hik
        refine Fin.cases (fun _ => ?_) (fun j hik' => ?_) i hik
        · simp [M, φ', P, LinearMap.toMatrix'_apply, Pi.single_eq_of_ne hk0]
        · simp [M, φ', P, LinearMap.toMatrix'_apply, Pi.single_eq_of_ne hk0,
            Pi.single_eq_of_ne (ne_of_lt hik')]
      have hdet : M.det = (z 0) ^ n := by
        rw [Matrix.det_of_isLowerTriangular M htri, Fin.prod_univ_succ]
        have h00 : M 0 0 = 1 := by simp [M, φ', P, LinearMap.toMatrix'_apply]
        have hjj : ∀ j : Fin n, M j.succ j.succ = z 0 := fun j => by
          simp [M, φ', P, LinearMap.toMatrix'_apply]
        simp [h00, hjj]
      rw [hdet, abs_of_pos (pow_pos hz n)]
    rw [← hφ_img, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas hφ_deriv hφ_inj g']
    rw [setLIntegral_congr_fun hU_meas fun z hz => by rw [hφ_det z hz]]
    rw [← lintegral_indicator hU_meas]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have he_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
    have hF_meas : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        U.indicator (fun z => ENNReal.ofReal ((z 0) ^ n) * g' (φ z)) (e p)) := by
      have h1 : Measurable (fun z : Fin (n + 1) → ℝ => ENNReal.ofReal ((z 0) ^ n) * g' (φ z)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply 0).pow_const n)).mul
          (hmeas_g'.comp hφ_cont.measurable)
      exact (h1.indicator hU_meas).comp e.measurable
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF_meas.aemeasurable]
    have hslice : ∀ t : Fin n → ℝ,
        ∫⁻ s : ℝ, U.indicator (fun z => ENNReal.ofReal ((z 0) ^ n) * g' (φ z)) (e (s, t)) =
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
            (ENNReal.ofReal ((gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2))) *
              h (gnomonicSphere t)) := by
      intro t
      set D := gnomonicDenom t
      have hD_pos : 0 < D := gnomonicDenom_pos t
      set a := (Real.sqrt D)⁻¹
      have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hD_pos)
      have heval : ∀ s : ℝ,
          U.indicator (fun z => ENNReal.ofReal ((z 0) ^ n) * g' (φ z)) (e (s, t)) =
            (Ioc (0 : ℝ) a).indicator
              (fun s => ENNReal.ofReal (s ^ n) * h (gnomonicSphere t)) s := fun s => by
        have he_apply : e (s, t) = Fin.cons s t := by
          ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
        have he0 : e (s, t) 0 = s := by simp [he_apply]
        by_cases hs : 0 < s
        · have hmemU : e (s, t) ∈ U := by simpa [U, he0] using hs
          have hφ_eq : φ (e (s, t)) = s • Fin.cons (1 : ℝ) t := by
            ext i; refine Fin.cases (by simp [φ, he_apply]) (fun j => by simp [φ, he_apply]) i
          have hnorm : ‖WithLp.toLp 2 (φ (e (s, t)))‖ = s * Real.sqrt D := by
            rw [EuclideanSpace.norm_eq]
            have hsum : ∑ i : Fin (n + 1), ‖(WithLp.toLp 2 (φ (e (s, t)))).ofLp i‖ ^ 2 =
                s ^ 2 * D := by
              simp only [hφ_eq, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.cons_zero,
                Fin.cons_succ, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
              dsimp only [D, gnomonicDenom]; ring
            rw [hsum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
          have hle_iff : ‖WithLp.toLp 2 (φ (e (s, t)))‖ ≤ 1 ↔ s ≤ a := by
            rw [hnorm]
            constructor
            · intro h1
              calc s = s * Real.sqrt D * a := by
                    dsimp only [a]; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
                _ ≤ 1 * a := mul_le_mul_of_nonneg_right h1 ha_pos.le
                _ = a := one_mul a
            · intro h1
              calc s * Real.sqrt D ≤ a * Real.sqrt D :=
                    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg D)
                _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hD_pos).ne'
          have h0pos : 0 < (WithLp.toLp 2 (φ (e (s, t)))).ofLp 0 := by
            simpa [hφ_eq] using hs
          by_cases hsa : s ≤ a
          · have hcond : 0 < (WithLp.toLp 2 (φ (e (s, t)))).ofLp 0 ∧
                ‖WithLp.toLp 2 (φ (e (s, t)))‖ ≤ 1 := ⟨h0pos, hle_iff.mpr hsa⟩
            have hunit : (⟨‖WithLp.toLp 2 (φ (e (s, t)))‖⁻¹ • WithLp.toLp 2 (φ (e (s, t))), by
                have hne : WithLp.toLp 2 (φ (e (s, t))) ≠ 0 := fun h0 => by
                  rw [h0] at h0pos; simp at h0pos
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
                  inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']⟩ : sphere (0 : E) 1) =
                gnomonicSphere t := by
              apply Subtype.ext
              ext i
              have hs_ne : s ≠ 0 := hs.ne'
              have hrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
              change (‖WithLp.toLp 2 (φ (e (s, t)))‖⁻¹ • WithLp.toLp 2 (φ (e (s, t)))).ofLp i =
                gnomonicUnit t i
              rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hnorm, hφ_eq]
              simp only [gnomonicUnit, Pi.smul_apply, smul_eq_mul]
              dsimp only [D]
              field_simp [hs_ne, hrt_ne]
            rw [indicator_of_mem hmemU, indicator_of_mem (Set.mem_Ioc.mpr ⟨hs, hsa⟩), he0]
            dsimp only [g', g]
            rw [dite_eq_left_of_eq_true (eq_true hcond), hunit]
          · have hnot : ¬ (0 < (WithLp.toLp 2 (φ (e (s, t)))).ofLp 0 ∧
                ‖WithLp.toLp 2 (φ (e (s, t)))‖ ≤ 1) := fun hc => hsa (hle_iff.mp hc.2)
            rw [indicator_of_mem hmemU, indicator_of_notMem (by simp [hsa])]
            simp [g', g, hnot]
        · have hnotU : e (s, t) ∉ U := by simpa [U, he0] using hs
          rw [indicator_of_notMem hnotU, indicator_of_notMem (by simp [hs])]
      simp_rw [heval]
      rw [lintegral_indicator measurableSet_Ioc, lintegral_mul_const _ (by fun_prop)]
      have hint_s : ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (s ^ n) =
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * D ^ (-((n + 1 : ℝ) / 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((continuous_pow n).integrableOn_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => pow_nonneg hs.1.le n)]
        rw [← intervalIntegral.integral_of_le ha_pos.le, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero]
        congr 1
        have hapow : a ^ (n + 1) = D ^ (-((n + 1 : ℝ) / 2)) := by
          dsimp only [a]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hD_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hD_pos.le]
          congr 1; push_cast; ring
        rw [hapow, div_eq_inv_mul]
      rw [hint_s, ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp_rw [hslice]
    rw [lintegral_const_mul]
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).pow 2)).rpow_const
          (fun _ => Or.inl (gnomonicDenom_pos _).ne')).measurable).mul
      (hh.comp measurable_gnomonicSphere)
  -- Combine `hpolar` and `hgnom` by cancelling `ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ 0, ≠ ⊤`.
  have hfac_ne0 : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfac_top : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcomb := hpolar.symm.trans hgnom
  exact (ENNReal.mul_right_inj hfac_ne0 hfac_top).mp hcomb

/-! ### 4. Fréchet Derivative and Frame Determinant of the Gnomonic Chart -/

/-- Fréchet derivative of `gnomonicUnit` at `t : Fin n → ℝ`. -/
@[expose]
noncomputable def gnomonicDeriv {n : ℕ} (t : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    let D := gnomonicDenom t
    let s := (Real.sqrt D)⁻¹
    let linDot : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin n, t j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
    Fin.cases
      ((-s / D) • linDot)
      (fun k => s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k +
        ((-s * t k) / D) • linDot) i

lemma gnomonicDeriv_apply {n : ℕ} (t δt : Fin n → ℝ) :
    gnomonicDeriv t δt =
      (Real.sqrt (gnomonicDenom t))⁻¹ •
        (Fin.cons 0 δt - (vecDot t δt / gnomonicDenom t) • Fin.cons 1 t) := by
  ext i
  have hdot : (∑ j : Fin n, t j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) δt = vecDot t δt := by
    simp [vecDot]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [gnomonicDeriv, hdot]; ring
  · simp [gnomonicDeriv, hdot]; ring

lemma hasFDerivAt_gnomonicUnit {n : ℕ} (t : Fin n → ℝ) :
    HasFDerivAt (gnomonicUnit (n := n)) (gnomonicDeriv t) t := by
  set D := gnomonicDenom t
  have hD_pos : 0 < D := gnomonicDenom_pos t
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  let linDot : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, t j • P j
  have hD_deriv : HasFDerivAt (gnomonicDenom (n := n)) ((2 : ℝ) • linDot) t := by
    have hsum : HasFDerivAt (fun w : Fin n → ℝ => ∑ j : Fin n, (w j) ^ 2)
        (∑ j : Fin n, ((2 : ℝ) * t j) • P j) t := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hsq : HasFDerivAt (fun w : Fin n → ℝ => (w j) ^ 2) ((2 * t j) • P j) t := by
        simpa [P, mul_comm, mul_assoc] using ((P j).hasFDerivAt (x := t)).pow 2
      exact hsq
    have hlin : (∑ j : Fin n, ((2 : ℝ) * t j) • P j) = (2 : ℝ) • linDot := by
      ext δt; simp [linDot, Finset.mul_sum, mul_assoc]
    rw [hlin] at hsum
    exact hsum.const_add (1 : ℝ)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt D)) D := Real.hasDerivAt_sqrt hD_pos.ne'
  have hinv : HasDerivAt (fun x : ℝ => (Real.sqrt x)⁻¹)
      (-((Real.sqrt D)⁻¹ / (2 * D))) D := by
    have h1 := hsqrt.inv (Real.sqrt_pos.mpr hD_pos).ne'
    have heq : -(1 / (2 * Real.sqrt D)) / Real.sqrt D ^ 2 = -((Real.sqrt D)⁻¹ / (2 * D)) := by
      have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      rw [Real.sq_sqrt hD_pos.le]
      field_simp [hrt, hD_pos.ne']
    rw [heq] at h1
    exact h1
  have hs_deriv : HasFDerivAt (fun w : Fin n → ℝ => (Real.sqrt (gnomonicDenom w))⁻¹)
      ((-(Real.sqrt D)⁻¹ / D) • linDot) t := by
    have hcomp := hinv.comp_hasFDerivAt t hD_deriv
    have heq : (-((Real.sqrt D)⁻¹ / (2 * D))) • ((2 : ℝ) • linDot) =
        (-(Real.sqrt D)⁻¹ / D) • linDot := by
      ext δt; simp; ring
    rw [heq] at hcomp
    exact hcomp
  refine hasFDerivAt_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · have h0 : (fun w : Fin n → ℝ => gnomonicUnit w 0) =
        (fun w : Fin n → ℝ => (Real.sqrt (gnomonicDenom w))⁻¹) := by
      ext w; simp [gnomonicUnit]
    rw [h0]
    exact hs_deriv
  · have hmul : HasFDerivAt (fun w : Fin n → ℝ => gnomonicUnit w k.succ)
        ((Real.sqrt D)⁻¹ • P k + t k • (-(Real.sqrt D)⁻¹ / D) • linDot) t :=
      hs_deriv.mul ((P k).hasFDerivAt (x := t))
    have heq : (Real.sqrt D)⁻¹ • P k + t k • (-(Real.sqrt D)⁻¹ / D) • linDot =
        (Real.sqrt D)⁻¹ • P k + (-(Real.sqrt D)⁻¹ * t k / D) • linDot := by
      ext δt; simp; ring
    rw [heq] at hmul
    exact hmul

lemma vecDot_gnomonicDeriv_unit {n : ℕ} (t δt : Fin n → ℝ) :
    vecDot (gnomonicDeriv t δt) (gnomonicUnit t) = 0 := by
  have hD : 0 < gnomonicDenom t := gnomonicDenom_pos t
  rw [gnomonicDeriv_apply]
  have h1 : vecDot (Fin.cons (0 : ℝ) δt) (Fin.cons (1 : ℝ) t) = vecDot t δt := by
    simp only [vecDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : vecDot (Fin.cons (1 : ℝ) t) (Fin.cons (1 : ℝ) t) = gnomonicDenom t := by
    simp only [vecDot, gnomonicDenom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, sq]
  have hexp : vecDot ((Real.sqrt (gnomonicDenom t))⁻¹ •
      (Fin.cons 0 δt - (vecDot t δt / gnomonicDenom t) • Fin.cons 1 t))
      ((Real.sqrt (gnomonicDenom t))⁻¹ • Fin.cons 1 t) =
      (Real.sqrt (gnomonicDenom t))⁻¹ ^ 2 *
        (vecDot (Fin.cons 0 δt) (Fin.cons 1 t) -
          (vecDot t δt / gnomonicDenom t) * vecDot (Fin.cons 1 t) (Fin.cons 1 t)) := by
    dsimp only [vecDot]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  change vecDot ((Real.sqrt (gnomonicDenom t))⁻¹ •
      (Fin.cons 0 δt - (vecDot t δt / gnomonicDenom t) • Fin.cons 1 t))
      ((Real.sqrt (gnomonicDenom t))⁻¹ • Fin.cons 1 t) = 0
  rw [hexp, h1, h2, div_mul_cancel₀ _ hD.ne', sub_self, mul_zero]

lemma vecDot_gnomonicDeriv {n : ℕ} (t δt₁ δt₂ : Fin n → ℝ) :
    vecDot (gnomonicDeriv t δt₁) (gnomonicDeriv t δt₂) =
      (gnomonicDenom t)⁻¹ *
        (vecDot δt₁ δt₂ - vecDot t δt₁ * vecDot t δt₂ / gnomonicDenom t) := by
  have hD : 0 < gnomonicDenom t := gnomonicDenom_pos t
  set D := gnomonicDenom t
  set s := (Real.sqrt D)⁻¹
  have hs2 : s ^ 2 = D⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hD.le]
  rw [gnomonicDeriv_apply, gnomonicDeriv_apply]
  have h01 : vecDot (Fin.cons (0 : ℝ) δt₁) (Fin.cons (0 : ℝ) δt₂) = vecDot δt₁ δt₂ := by
    simp [vecDot, Fin.sum_univ_succ]
  have h1t : vecDot (Fin.cons (0 : ℝ) δt₁) (Fin.cons (1 : ℝ) t) = vecDot t δt₁ := by
    simp only [vecDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2t : vecDot (Fin.cons (1 : ℝ) t) (Fin.cons (0 : ℝ) δt₂) = vecDot t δt₂ := by
    simp [vecDot, Fin.sum_univ_succ]
  have htt : vecDot (Fin.cons (1 : ℝ) t) (Fin.cons (1 : ℝ) t) = D := by
    simp only [vecDot, D, gnomonicDenom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_one, sq]
  have hexp : vecDot (s • (Fin.cons 0 δt₁ - (vecDot t δt₁ / D) • Fin.cons 1 t))
      (s • (Fin.cons 0 δt₂ - (vecDot t δt₂ / D) • Fin.cons 1 t)) =
      s ^ 2 * (vecDot (Fin.cons 0 δt₁) (Fin.cons 0 δt₂)
        - (vecDot t δt₂ / D) * vecDot (Fin.cons 0 δt₁) (Fin.cons 1 t)
        - (vecDot t δt₁ / D) * vecDot (Fin.cons 1 t) (Fin.cons 0 δt₂)
        + (vecDot t δt₁ / D) * (vecDot t δt₂ / D) *
            vecDot (Fin.cons 1 t) (Fin.cons 1 t)) := by
    dsimp only [vecDot]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hs2, h01, h1t, h2t, htt]
  field_simp [hD.ne']
  ring

/-- `n × n` matrix of `Q_{u(t)} ∘ du(t)` on coordinates `1..n`. -/
@[expose]
noncomputable def gnomonicFrameMat {n : ℕ} (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j 1)) k.succ

/-- Exact Jacobian determinant of the Householder-framed gnomonic tangent map:
`|(gnomonicFrameMat t).det| = (1 + ‖t‖²)^{-(n+1)/2}`. -/
theorem abs_det_gnomonicFrameMat {n : ℕ} (t : Fin n → ℝ) :
    |(gnomonicFrameMat t).det| = (gnomonicDenom t) ^ (-((n + 1 : ℝ) / 2)) := by
  set D := gnomonicDenom t
  have hD_pos : 0 < D := gnomonicDenom_pos t
  have hu : vecDot (gnomonicUnit t) (gnomonicUnit t) = 1 := by
    simpa [vecDot, sq] using gnomonicUnit_norm_sq t
  have hu0 : 1 + gnomonicUnit t 0 ≠ 0 := by linarith [gnomonicUnit_zero_pos t]
  have hzero0 : ∀ j : Fin n,
      householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j 1)) 0 = 0 := fun j => by
    let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
    have h0 : householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j 1)) 0 =
        vecDot (householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j 1))) e0 := by
      dsimp only [vecDot, e0]; rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [h0, householderVec_symm_dot, householderVec_e0 hu hu0]
    have : vecDot (gnomonicDeriv t (Pi.single j 1)) (-gnomonicUnit t) =
        -vecDot (gnomonicDeriv t (Pi.single j 1)) (gnomonicUnit t) := by
      simp [vecDot, Finset.sum_neg_distrib]
    rw [this, vecDot_gnomonicDeriv_unit, neg_zero]
  let A : Matrix (Fin n) (Fin n) ℝ := gnomonicFrameMat t
  let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ => -(D⁻¹ * t j)
  let R : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => t j
  have hgram : Aᵀ * A = D⁻¹ • (1 + C * R) := by
    ext j₁ j₂
    have hdot_k : (Aᵀ * A) j₁ j₂ =
        vecDot (householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j₁ 1)))
          (householderVec (gnomonicUnit t) (gnomonicDeriv t (Pi.single j₂ 1))) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, gnomonicFrameMat, Matrix.of_apply,
        vecDot, Fin.sum_univ_succ, hzero0, zero_mul, zero_add]
    rw [hdot_k, householderVec_dot_eq hu hu0, vecDot_gnomonicDeriv]
    have hdt : vecDot (Pi.single j₁ (1 : ℝ)) (Pi.single j₂ (1 : ℝ)) =
        if j₁ = j₂ then 1 else 0 := by
      dsimp only [vecDot]; rw [Finset.sum_eq_single j₁]
      · by_cases h : j₁ = j₂ <;> simp [h]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have ht1 : vecDot t (Pi.single j₁ (1 : ℝ)) = t j₁ := by
      dsimp only [vecDot]; rw [Finset.sum_eq_single j₁]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have ht2 : vecDot t (Pi.single j₂ (1 : ℝ)) = t j₂ := by
      dsimp only [vecDot]; rw [Finset.sum_eq_single j₂]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    rw [hdt, ht1, ht2]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.sum_unique, C, R, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdet_sq : (A.det) ^ 2 = (D⁻¹) ^ (n + 1) := by
    have h1 : (A.det) ^ 2 = (Aᵀ * A).det := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [h1, hgram, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm]
    have h1x1 : (1 + R * C).det = D⁻¹ := by
      rw [Matrix.det_unique]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, C, R, Matrix.of_apply]
      have hsum : ∑ j : Fin n, t j * -(D⁻¹ * t j) = -(D⁻¹ * (D - 1)) := by
        dsimp only [D, gnomonicDenom]
        rw [add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]; field_simp [hD_pos.ne']; ring
    rw [h1x1, pow_succ]
  have hsq : |A.det| ^ 2 = (D ^ (-((n + 1 : ℝ) / 2))) ^ 2 := by
    rw [sq_abs, hdet_sq]
    have hL : (D⁻¹) ^ (n + 1) = D ^ (-((n + 1 : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul hD_pos.le]
      congr 1; push_cast; ring
    have hR : (D ^ (-((n + 1 : ℝ) / 2))) ^ 2 = D ^ (-((n + 1 : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      congr 1; push_cast; ring
    rw [hL, hR]
  have hpos_r : 0 ≤ D ^ (-((n + 1 : ℝ) / 2)) := Real.rpow_nonneg hD_pos.le _
  nlinarith [sq_nonneg (|A.det| - D ^ (-((n + 1 : ℝ) / 2))), abs_nonneg A.det]

end

end ConvexGeom
