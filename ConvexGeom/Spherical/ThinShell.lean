/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.BlaschkePetkantschin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polar Thin-Shell Integration and Spherical Hyperplane Parametrization

This module provides reusable thin-shell spherical integration tools and the hyperplane-section
parametrization `sphericalBPMap` used to deduce the spherical Blaschke–Petkantschin formula from
its affine counterpart `ConvexGeom.lintegral_affineBlaschkePetkantschin`:

* `ConvexGeom.sphericalBPMap`, `ConvexGeom.sphericalBPPoint`: parametrization of `(m + 2)`-tuples
  on the spherical slice `S^{m+1} ∩ H(u, p)` from `u ∈ S^{m+1}`, `p ∈ [-1, 1]`, and
  `v : Fin (m + 2) → S^m`.
* `ConvexGeom.lintegral_shell_pi`: exact multi-factor polar-shell integration formula on
  `Fin k → EuclideanSpace ℝ (Fin (n + 1))` for any spherical shell `a < ‖xᵢ‖ < b` (`0 < a < b`).
* `ConvexGeom.integrableOn_one_sub_sq_inv_sqrt`: Lebesgue integrability of `(1 - p²)^{-1/2}` on
  `(-1, 1)`.
* `ConvexGeom.tendsto_lhs_thinShell`: thin-shell convergence
  `ε^{-(m+2)} ∫_{1 < ‖xᵢ‖ < 1+ε} g(x) dx → ∫_{(S^{m+1})^{m+2}} g dσ^{⊗(m+2)}` for continuous
  nonnegative `g`.
* `ConvexGeom.interior_integrand_bound`: uniform dominating bound for the thin-shell
  Blaschke–Petkantschin interior integrand across all dimensions `m ≥ 0`.
-/

open MeasureTheory Set Finset Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology Pointwise

namespace ConvexGeom

public section

/-! ### 1. Spherical Hyperplane Parametrization -/

/-- Parametrization of `(m + 2)`-tuples on the spherical section `S^{m+1} ∩ H(u, p)` from
`u ∈ S^{m+1}`, signed height `p`, and unit directions `v : Fin (m + 2) → S^m`. -/
@[expose]
noncomputable def sphericalBPMap {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (p : ℝ)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) :=
  bpHyperplaneMap u p (fun i => Real.sqrt (1 - p ^ 2) • (v i).1.ofLp)

lemma norm_sphericalBPMap_eq_one {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (i : Fin (m + 2)) :
    ‖sphericalBPMap u p v i‖ = 1 := by
  have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hsq : ‖sphericalBPMap u p v i‖ ^ 2 = 1 := by
    rw [sphericalBPMap, norm_sq_bpHyperplaneMap]
    have hsum : ∑ j : Fin (m + 1), (Real.sqrt (1 - p ^ 2) * (v i).1.ofLp j) ^ 2 =
        (1 - p ^ 2) * ∑ j : Fin (m + 1), ((v i).1.ofLp j) ^ 2 := by
      simp_rw [mul_pow, Real.sq_sqrt hp2, ← Finset.mul_sum]
    have hv1 : ∑ j : Fin (m + 1), ((v i).1.ofLp j) ^ 2 = 1 := by
      have hnorm : ‖(v i).1‖ = 1 := mem_sphere_zero_iff_norm.mp (v i).2
      have hsq' : ‖(v i).1‖ ^ 2 = ∑ j : Fin (m + 1), ((v i).1.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [← hsq', hnorm, one_pow]
    change p ^ 2 + ∑ j : Fin (m + 1), (Real.sqrt (1 - p ^ 2) * (v i).1.ofLp j) ^ 2 = 1
    rw [hsum, hv1, mul_one]; ring
  nlinarith [norm_nonneg (sphericalBPMap u p v i)]

lemma inner_sphericalBPMap_normal {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (p : ℝ)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (i : Fin (m + 2)) :
    ⟪sphericalBPMap u p v i, u.1⟫ = p :=
  inner_bpHyperplaneMap_normal u p _ i

/-- Sphere-valued version of `sphericalBPMap` (clamping `p` to `[-1, 1]` so it is globally defined
without proof obligations and agrees with `sphericalBPMap` for all `p ∈ [-1, 1]`). -/
@[expose]
noncomputable def sphericalBPPoint {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (p : ℝ)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (i : Fin (m + 2)) : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
  ⟨sphericalBPMap u (max (-1) (min 1 p)) v i,
    mem_sphere_zero_iff_norm.mpr <|
      norm_sphericalBPMap_eq_one u
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ v i⟩

lemma sphericalBPPoint_coe_eq {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (i : Fin (m + 2)) :
    (sphericalBPPoint u p v i : EuclideanSpace ℝ (Fin (m + 2))) = sphericalBPMap u p v i := by
  have hq : max (-1 : ℝ) (min 1 p) = p := by
    rw [min_eq_right hp.2, max_eq_right hp.1]
  simp [sphericalBPPoint, hq]

lemma continuous_bpHyperplaneMap_y {n : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : ℝ) :
    Continuous (fun y : Fin (n + 1) → Fin n → ℝ => bpHyperplaneMap u p y) := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have hcons_c : ∀ k : Fin (n + 1),
      Continuous (fun y : Fin (n + 1) → Fin n → ℝ =>
        (Fin.cons (α := fun _ => ℝ) (0 : ℝ) (y i)) k) :=
    fun k => Fin.cases continuous_const
      (fun l => (continuous_apply l).comp (continuous_apply i)) k
  have hlin : Continuous (fun y : Fin (n + 1) → Fin n → ℝ => hyperplaneEmbed u.1.ofLp (y i) j) := by
    dsimp only [hyperplaneEmbed]
    split_ifs
    · dsimp only [householderVec, vecDot]
      refine (hcons_c j).sub ?_
      refine ((continuous_finsetSum Finset.univ fun k _ =>
        (hcons_c k).mul continuous_const).div_const _).mul continuous_const
    · dsimp only [householderVec, vecDot]
      refine (hcons_c j).sub ?_
      refine ((continuous_finsetSum Finset.univ fun k _ =>
        (hcons_c k).mul continuous_const).div_const _).mul continuous_const
  exact continuous_const.add hlin

lemma continuous_sphericalBPMap_v {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (p : ℝ) :
    Continuous (fun v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      sphericalBPMap u p v) := by
  refine (continuous_bpHyperplaneMap_y u p).comp ?_
  refine continuous_pi fun i => continuous_pi fun j => continuous_const.mul ?_
  exact ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).comp (continuous_apply i)

lemma continuous_abs_det_simplexEdgeMatrix (n : ℕ) :
    Continuous (fun y : Fin (n + 1) → Fin n → ℝ => |(simplexEdgeMatrix y).det|) := by
  refine continuous_abs.comp ?_
  simp_rw [Matrix.det_apply']
  refine continuous_finsetSum Finset.univ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd Finset.univ fun i _ => ?_
  exact ((continuous_apply (σ i)).comp (continuous_apply i.succ)).sub
    ((continuous_apply (σ i)).comp (continuous_apply 0))

/-! ### 2. Multi-Factor Polar Shell Integration -/

/-- Radial Jacobian density `(b - a) * (a + (b - a) s)^n` on `s ∈ (0, 1)` for a shell
`a < ‖x‖ < b` in `ℝ^{n+1}`. -/
private noncomputable def shellDensity (n : ℕ) (a b s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((b - a) * (a + (b - a) * s) ^ n)

private lemma measurable_shellDensity (n : ℕ) (a b : ℝ) : Measurable (shellDensity n a b) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const n))

/-- Finite radial measure on `ℝ` supported on `(0, 1)` with density `shellDensity n a b`. -/
private noncomputable def shellRadial (n : ℕ) (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (shellDensity n a b)

private lemma isFiniteMeasure_shellRadial (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsFiniteMeasure (shellRadial n a b) := by
  refine ⟨?_⟩
  rw [shellRadial, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ s ∈ Ioo (0 : ℝ) 1,
      shellDensity n a b s ≤ ENNReal.ofReal ((b - a) * b ^ n) := fun s hs => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : a + (b - a) * s ≤ b := by nlinarith [hs.2, hab]
    have h0 : 0 ≤ a + (b - a) * s := by nlinarith [ha, hs.1, hab]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (sub_pos.mpr hab).le
  calc
    ∫⁻ s in Ioo (0 : ℝ) 1, shellDensity n a b s
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((b - a) * b ^ n) :=
        setLIntegral_mono' measurableSet_Ioo hle
    _ = ENNReal.ofReal ((b - a) * b ^ n) * volume (Ioo (0 : ℝ) 1) :=
        setLIntegral_const (Ioo (0 : ℝ) 1) _
    _ < ⊤ := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_lt_top

/-- Single-factor polar shell map `(w, s) ↦ (a + (b - a) s) • w` pushing forward
`volume.toSphere × shellRadial n a b` to `volume.restrict {x | a < ‖x‖ < b}`. -/
private lemma measurePreserving_shell_one (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    MeasurePreserving
      (fun p : sphere (0 : E) 1 × ℝ => (a + (b - a) * p.2) • p.1.1)
      ((volume : Measure E).toSphere.prod (shellRadial n a b))
      ((volume : Measure E).restrict {x : E | a < ‖x‖ ∧ ‖x‖ < b}) := by
  intro E
  have hmeas_φ : Measurable (fun p : sphere (0 : E) 1 × ℝ => (a + (b - a) * p.2) • p.1.1) :=
    ((measurable_const.add (measurable_const.mul measurable_snd)).smul
      (measurable_subtype_coe.comp measurable_fst))
  refine ⟨hmeas_φ, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas_φ hS, Measure.restrict_apply hS]
  have hS_ann : MeasurableSet {x : E | a < ‖x‖ ∧ ‖x‖ < b} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hsub0 : S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b} ⊆ ({(0 : E)}ᶜ : Set E) := by
    intro x hx h0
    rw [Set.mem_singleton_iff] at h0
    have hnorm0 : ‖x‖ = 0 := by rw [h0, norm_zero]
    linarith [hx.2.1]
  have hmp_pol := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E - 1 = n := by simp [E]
  have hvol_eq : (volume : Measure E) (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}) =
      ((volume : Measure E).comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E))
        ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹' (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})) := by
    rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl volume,
      Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsub0]
  rw [hvol_eq]
  have hT_meas : MeasurableSet
      ((homeomorphUnitSphereProd E).symm ⁻¹'
        ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹' (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}))) :=
    ((hS.inter hS_ann).preimage measurable_subtype_coe).preimage
      (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hpre_eq : ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹'
        (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})) =
      (homeomorphUnitSphereProd E) ⁻¹'
        ((homeomorphUnitSphereProd E).symm ⁻¹'
          ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹'
            (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}))) := by
    ext x
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  rw [hpre_eq, hmp_pol.measure_preimage hT_meas.nullMeasurableSet, hdim]
  have : IsFiniteMeasure (shellRadial n a b) := isFiniteMeasure_shellRadial n ha hab
  rw [Measure.prod_apply (hS.preimage hmeas_φ), Measure.prod_apply hT_meas]
  refine lintegral_congr fun u => ?_
  let ψ : ℝ ≃ᵐ ℝ :=
    { toFun := fun s => a + (b - a) * s
      invFun := fun r => (r - a) / (b - a)
      left_inv := fun s => by have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring
      right_inv := fun r => by have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp; ring
      measurable_toFun := measurable_const.add (measurable_const.mul measurable_id)
      measurable_invFun := (measurable_id.sub measurable_const).div_const _ }
  have hψ_mp : MeasurePreserving ψ (ENNReal.ofReal (b - a) • (volume : Measure ℝ)) volume := by
    refine ⟨ψ.measurable, ?_⟩
    ext t ht
    rw [Measure.map_apply ψ.measurable ht, smul_apply, smul_eq_mul]
    have hpre : ψ ⁻¹' t = (b - a)⁻¹ • ((-a) +ᵥ t) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add,
        smul_eq_mul, ψ]
      constructor
      · intro hs
        refine ⟨(b - a) * s, ⟨a + (b - a) * s, hs, by ring⟩, ?_⟩
        have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        field_simp
      · rintro ⟨_, ⟨r, hr, rfl⟩, hsr⟩
        have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        have hEq : a + (b - a) * s = r := by rw [← hsr]; field_simp; ring
        change a + (b - a) * s ∈ t
        rwa [hEq]
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr (sub_pos.mpr hab).le),
      Module.finrank_self, pow_one, measure_vadd,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab), ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have hS1_meas : MeasurableSet (Prod.mk u ⁻¹' ((fun p : sphere (0 : E) 1 × ℝ =>
      (a + (b - a) * p.2) • p.1.1) ⁻¹' S)) :=
    (hS.preimage hmeas_φ).preimage measurable_prodMk_left
  rw [shellRadial, withDensity_apply _ hS1_meas, Measure.restrict_restrict hS1_meas]
  have hS2_meas : MeasurableSet (Prod.mk u ⁻¹' ((homeomorphUnitSphereProd E).symm ⁻¹'
      ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹' (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})))) :=
    hT_meas.preimage measurable_prodMk_left
  rw [Measure.volumeIoiPow, withDensity_apply _ hS2_meas,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r ^ n))]
  have himg : Subtype.val '' (Prod.mk u ⁻¹' ((homeomorphUnitSphereProd E).symm ⁻¹'
        ((Subtype.val : ({(0 : E)}ᶜ : Set E) → E) ⁻¹' (S ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})))) =
      {r : ℝ | a < r ∧ r < b ∧ r • u.1 ∈ S} := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Subtype.exists]
    constructor
    · rintro ⟨x, hx, ⟨hSmem, hnorm⟩, rfl⟩
      have hval : (homeomorphUnitSphereProd E).symm (u, ⟨x, hx⟩) =
          ⟨x • u.1, smul_ne_zero (ne_of_gt hx) (ne_zero_of_mem_unit_sphere u)⟩ := rfl
      rw [hval] at hSmem hnorm
      have hnu : ‖x • u.1‖ = x := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hx), mem_sphere_zero_iff_norm.mp u.2, mul_one]
      rw [hnu] at hnorm
      exact ⟨hnorm.1, hnorm.2, hSmem⟩
    · rintro ⟨har, hrb, hSr⟩
      have hr0 : 0 < r := lt_trans ha har
      refine ⟨r, hr0, ?_, rfl⟩
      have hval : ((homeomorphUnitSphereProd E).symm (u, ⟨r, hr0⟩) : E) = r • u.1 := rfl
      have hnu : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      exact ⟨by rw [hval]; exact hSr, by rw [hval, hnu]; exact ⟨har, hrb⟩⟩
  rw [himg]
  have hset_meas : MeasurableSet {r : ℝ | a < r ∧ r < b ∧ r • u.1 ∈ S} :=
    (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_lt measurable_id measurable_const).inter
        (hS.preimage (measurable_id.smul_const u.1)))
  have hmeas_rhs : Measurable (fun s : ℝ =>
      ({r : ℝ | a < r ∧ r < b ∧ r • u.1 ∈ S}).indicator (fun x => ENNReal.ofReal (x ^ n)) (ψ s)) :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)).indicator hset_meas).comp
      ψ.measurable
  rw [← lintegral_indicator hset_meas,
    ← hψ_mp.lintegral_comp_emb ψ.measurableEmbedding, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hmeas_rhs]
  rw [← lintegral_indicator (hS1_meas.inter measurableSet_Ioo)]
  refine lintegral_congr fun s => ?_
  have hψ_val : ψ s = a + (b - a) * s := rfl
  have hiff : s ∈ Prod.mk u ⁻¹' ((fun p : sphere (0 : E) 1 × ℝ =>
        (a + (b - a) * p.2) • p.1.1) ⁻¹' S) ∩ Ioo (0 : ℝ) 1 ↔
      ψ s ∈ {r : ℝ | a < r ∧ r < b ∧ r • u.1 ∈ S} := by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq, hψ_val]
    constructor
    · rintro ⟨hmem, hs0, hs1⟩
      exact ⟨by nlinarith, by nlinarith, hmem⟩
    · rintro ⟨ha', hb', hmem⟩
      exact ⟨hmem, by nlinarith, by nlinarith⟩
  by_cases hs : s ∈ Prod.mk u ⁻¹' ((fun p : sphere (0 : E) 1 × ℝ =>
      (a + (b - a) * p.2) • p.1.1) ⁻¹' S) ∩ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hs, indicator_of_mem (hiff.mp hs), shellDensity,
      ← ENNReal.ofReal_mul (sub_pos.mpr hab).le]
    rfl
  · rw [indicator_of_notMem hs, indicator_of_notMem (mt hiff.mpr hs), mul_zero]

/-- Product of measurable non-negative functions integrates to the product of integrals
under `Measure.pi`. -/
private lemma lintegral_pi_prod_fin {α : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} (μ : Fin k → Measure α) [∀ i, SigmaFinite (μ i)]
      {f : Fin k → α → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      ∫⁻ s : Fin k → α, ∏ i : Fin k, f i (s i) ∂Measure.pi μ =
        ∏ i : Fin k, ∫⁻ x : α, f i x ∂μ i
  | 0, μ, _, f, _ => by
      simp [lintegral_const]
  | k + 1, μ, _, f, hf => by
      have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k + 1) => α) μ 0
      let g : α × (Fin k → α) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)
      have heq : ∫⁻ s : Fin (k + 1) → α, ∏ i : Fin (k + 1), f i (s i) ∂Measure.pi μ =
          ∫⁻ s : Fin (k + 1) → α,
            g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0) s) ∂Measure.pi μ :=
        lintegral_congr fun s => by
          simp [g, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      rw [heq, hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding]
      dsimp only [g]
      have hmeas_tail : Measurable (fun g : Fin k → α => ∏ j : Fin k, f j.succ (g j)) :=
        Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
      have hmeas_p : Measurable (fun p : α × (Fin k → α) =>
          f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul (hmeas_tail.comp measurable_snd)
      rw [lintegral_prod _ hmeas_p.aemeasurable]
      simp_rw [lintegral_const_mul _ hmeas_tail]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
      congr 1
      have hsucc : (fun j : Fin k => μ ((0 : Fin (k + 1)).succAbove j)) =
          (fun j : Fin k => μ j.succ) := funext fun j => by rw [Fin.succAbove_zero]
      rw [hsucc]
      exact lintegral_pi_prod_fin (fun j => μ j.succ) (fun j => hf j.succ)

/-- Product of `k` identical `shellRadial` measures equals `withDensity` of the product cube. -/
private lemma measure_pi_shellRadial (n k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Measure.pi (fun _ : Fin k => shellRadial n a b) =
      (Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))).withDensity
        (fun s => ∏ i : Fin k, shellDensity n a b (s i)) := by
  have : IsFiniteMeasure (shellRadial n a b) := isFiniteMeasure_shellRadial n ha hab
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), Measure.restrict_pi_pi]
  have hprod : ∫⁻ s : Fin k → ℝ,
        ∏ i : Fin k, shellDensity n a b (s i)
      ∂Measure.pi (fun i : Fin k =>
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).restrict (t i)) =
      ∏ i : Fin k, ∫⁻ s : ℝ, shellDensity n a b s
        ∂(((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).restrict (t i)) :=
    lintegral_pi_prod_fin _ (f := fun _ => shellDensity n a b)
      (fun _ => measurable_shellDensity n a b)
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [shellRadial, withDensity_apply _ (ht i)]

/-- Multi-factor polar shell integration formula on `Fin k → EuclideanSpace ℝ (Fin (n + 1))`
for any `0 < a < b`. -/
theorem lintegral_shell_pi {n k : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {h : (Fin k → EuclideanSpace ℝ (Fin (n + 1))) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : Fin k → EuclideanSpace ℝ (Fin (n + 1)),
        ({x | ∀ i, a < ‖x i‖ ∧ ‖x i‖ < b}).indicator h x =
      ∫⁻ w : Fin k → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (∫⁻ s : Fin k → ℝ,
          ({s | ∀ i, 0 < s i ∧ s i < 1}).indicator
            (fun s => ENNReal.ofReal ((b - a) ^ k * ∏ i, (a + (b - a) * s i) ^ n) *
              h (fun i => (a + (b - a) * s i) • (w i).1)) s)
      ∂Measure.pi (fun _ => (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ann : Set E := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hann_m : MeasurableSet ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hpi_set : {x : Fin k → E | ∀ i, a < ‖x i‖ ∧ ‖x i‖ < b} = Set.univ.pi (fun _ => ann) := by
    ext x; simp [ann]
  have : IsFiniteMeasure (shellRadial n a b) := isFiniteMeasure_shellRadial n ha hab
  have hmp_one := measurePreserving_shell_one n ha hab
  have hmp_pi : MeasurePreserving
      (fun (q : Fin k → sphere (0 : E) 1 × ℝ) (i : Fin k) => (a + (b - a) * (q i).2) • (q i).1.1)
      (Measure.pi fun _ : Fin k => (volume : Measure E).toSphere.prod (shellRadial n a b))
      (Measure.pi fun _ : Fin k => (volume : Measure E).restrict ann) :=
    measurePreserving_pi _ _ (fun _ => hmp_one)
  have hmp_arr := measurePreserving_arrowProdEquivProdArrow (sphere (0 : E) 1) ℝ (Fin k)
    (fun _ => (volume : Measure E).toSphere) (fun _ => shellRadial n a b)
  let φ : (Fin k → sphere (0 : E) 1) × (Fin k → ℝ) → (Fin k → E) :=
    fun p i => (a + (b - a) * p.2 i) • (p.1 i).1
  have hmp_φ : MeasurePreserving φ
      ((Measure.pi fun _ : Fin k => (volume : Measure E).toSphere).prod
        (Measure.pi fun _ : Fin k => shellRadial n a b))
      ((volume : Measure (Fin k → E)).restrict (Set.univ.pi fun _ => ann)) := by
    have hcomp := hmp_pi.comp hmp_arr.symm
    rw [← Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure E)) (fun _ => ann)] at hcomp
    exact hcomp
  rw [hpi_set, lintegral_indicator (MeasurableSet.univ_pi fun _ => hann_m),
    ← hmp_φ.lintegral_comp hh]
  rw [lintegral_prod (fun p => h (φ p)) (hh.comp hmp_φ.measurable).aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [measure_pi_shellRadial n k ha hab]
  have hmeas_w : Measurable (fun s : Fin k → ℝ => h (fun i => (a + (b - a) * s i) • (w i).1)) :=
    hh.comp (hmp_φ.measurable.comp (measurable_const.prodMk measurable_id))
  have hmeas_prod : Measurable (fun s : Fin k → ℝ => ∏ i : Fin k, shellDensity n a b (s i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_shellDensity n a b).comp (measurable_pi_apply i)
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_prod hmeas_w]
  rw [← Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure ℝ)) (fun _ => Ioo (0 : ℝ) 1)]
  have hcube : {s : Fin k → ℝ | ∀ i, 0 < s i ∧ s i < 1} =
      Set.univ.pi (fun _ : Fin k => Ioo (0 : ℝ) 1) := by ext s; simp
  rw [hcube, ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.univ.pi (fun _ : Fin k => Ioo (0 : ℝ) 1)
  · rw [indicator_of_mem hs, indicator_of_mem hs, Pi.mul_apply]
    congr 1
    have hnonneg : ∀ i : Fin k, 0 ≤ (b - a) * (a + (b - a) * s i) ^ n := fun i => by
      have hi : 0 < s i ∧ s i < 1 := hs i (Set.mem_univ i)
      exact mul_nonneg (sub_pos.mpr hab).le (pow_nonneg (by nlinarith [ha, hi.1, hab]) n)
    rw [show (∏ i : Fin k, shellDensity n a b (s i)) =
        ENNReal.ofReal (∏ i : Fin k, (b - a) * (a + (b - a) * s i) ^ n) from
      (ENNReal.ofReal_prod_of_nonneg fun i _ => hnonneg i).symm]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-! ### 3. Analytic Bounds and Thin-Shell Convergence -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma abs_det_simplexEdgeMatrix_le {n : ℕ} {R : ℝ} (_hR : 0 ≤ R)
    (y : Fin (n + 1) → Fin n → ℝ) (hy : ∀ i j, |y i j| ≤ R) :
    |(simplexEdgeMatrix y).det| ≤ (n.factorial : ℝ) * (2 * R) ^ n := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, simplexEdgeMatrix y (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, simplexEdgeMatrix y (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 * R) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        calc
          ∏ i : Fin n, |simplexEdgeMatrix y (σ i) i|
            ≤ ∏ _i : Fin n, (2 * R) := by
              refine finset_prod_le_prod_of_nonneg Finset.univ
                (fun i _ => abs_nonneg _) fun i _ => ?_
              rw [simplexEdgeMatrix_apply]
              calc
                |y i.succ (σ i) - y 0 (σ i)| ≤ |y i.succ (σ i)| + |y 0 (σ i)| :=
                  abs_sub _ _
                _ ≤ R + R := add_le_add (hy i.succ (σ i)) (hy 0 (σ i))
                _ = 2 * R := by ring
          _ = (2 * R) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (n.factorial : ℝ) * (2 * R) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma abs_coord_le_norm_euclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |v.ofLp j| ≤ ‖v‖ := by
  have h1 : |v.ofLp j| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    refine (Finset.single_le_sum (f := fun k => ‖v.ofLp k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_eq' ?_
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v.ofLp j), norm_nonneg v]

/-- `(1 - p²)^{-1/2}` is Lebesgue integrable on `(-1, 1)` (with integral `≤ π`). -/
theorem integrableOn_one_sub_sq_inv_sqrt :
    IntegrableOn (fun p : ℝ => (1 - p ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo (-1 : ℝ) 1) volume := by
  have hae_meas : AEStronglyMeasurable (fun p : ℝ => (1 - p ^ 2) ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable
  refine ⟨hae_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hlint_le : ∫⁻ p in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal Real.pi := by
    let s : ℕ → Set ℝ := fun k => Ioo (-(1 - (k + 2 : ℝ)⁻¹)) (1 - (k + 2 : ℝ)⁻¹)
    have hs_mono : Monotone s := fun i j hij x hx => by
      have hinv : (j + 2 : ℝ)⁻¹ ≤ (i + 2 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs_union : (⋃ k : ℕ, s k) = Ioo (-1 : ℝ) 1 := by
      ext p; simp only [Set.mem_iUnion, Set.mem_Ioo, s]
      constructor
      · rintro ⟨k, h1, h2⟩
        have hpos : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := by positivity
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have hδ : 0 < min (1 + p) (1 - p) := lt_min (by linarith) (by linarith)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        refine ⟨k, ?_, ?_⟩
        · have hk' : (k + 2 : ℝ)⁻¹ < 1 + p := by
            calc
              (k + 2 : ℝ)⁻¹ ≤ (k + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
              _ = 1 / (k + 1 : ℝ) := (one_div _).symm
              _ < min (1 + p) (1 - p) := hk
              _ ≤ 1 + p := min_le_left _ _
          linarith
        · have hk' : (k + 2 : ℝ)⁻¹ < 1 - p := by
            calc
              (k + 2 : ℝ)⁻¹ ≤ (k + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
              _ = 1 / (k + 1 : ℝ) := (one_div _).symm
              _ < min (1 + p) (1 - p) := hk
              _ ≤ 1 - p := min_le_right _ _
          linarith
    have hsup_ind :
        (Ioo (-1 : ℝ) 1).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ)))) =
        ⨆ k : ℕ, (s k).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ)))) := by
      ext p
      rw [iSup_apply]
      by_cases hp : p ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hp]
        rw [← hs_union, Set.mem_iUnion] at hp
        obtain ⟨k₀, hk₀⟩ := hp
        refine le_antisymm ?_ (iSup_le fun k => by
          by_cases hk : p ∈ s k <;> simp [hk])
        exact le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀])
      · rw [indicator_of_notMem hp]
        symm
        refine le_antisymm (iSup_le fun k => ?_) zero_le
        have hnot : p ∉ s k := fun h => hp (hs_union ▸ Set.mem_iUnion.mpr ⟨k, h⟩)
        rw [indicator_of_notMem hnot]
    have hmono_ind : Monotone (fun k : ℕ =>
        (s k).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ))))) :=
      fun i j hij p => by
        dsimp only
        by_cases hi : p ∈ s i
        · rw [indicator_of_mem hi, indicator_of_mem (hs_mono hij hi)]
        · rw [indicator_of_notMem hi]; exact zero_le
    have hmeas_ind : ∀ k : ℕ, Measurable (fun p : ℝ =>
        (s k).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ)))) p) := fun k =>
      (ENNReal.measurable_ofReal.comp
        ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _)).indicator
        measurableSet_Ioo
    rw [← lintegral_indicator measurableSet_Ioo, hsup_ind]
    have hl_sup : ∫⁻ a : ℝ,
          (⨆ k : ℕ, (s k).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ))))) a =
        ⨆ k : ℕ, ∫⁻ a : ℝ,
          (s k).indicator (fun p => ENNReal.ofReal ((1 - p ^ 2) ^ (-(1 / 2 : ℝ)))) a := by
      simp_rw [iSup_apply]
      exact lintegral_iSup hmeas_ind hmono_ind
    rw [hl_sup]
    refine iSup_le fun k => ?_
    rw [lintegral_indicator measurableSet_Ioo]
    set r : ℝ := 1 - (k + 2 : ℝ)⁻¹
    have hr0 : 0 < r := by
      have h2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hle : (k + 2 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      linarith
    have hr1 : r < 1 := by
      have hpos : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := by positivity
      linarith
    have hcont : ContinuousOn (fun p : ℝ => (1 - p ^ 2) ^ (-(1 / 2 : ℝ))) (Icc (-r) r) := by
      refine ContinuousOn.rpow_const (continuous_const.sub (continuous_id.pow 2)).continuousOn ?_
      intro p hp; left; nlinarith [hp.1, hp.2, hr1]
    have hderiv : ∀ p ∈ uIcc (-r) r,
        HasDerivAt Real.arcsin ((1 - p ^ 2) ^ (-(1 / 2 : ℝ))) p := fun p hp => by
      rw [Set.uIcc_of_le (by linarith : -r ≤ r)] at hp
      have hp1 : p ≠ -1 := by linarith [hp.1, hr1]
      have hp2 : p ≠ 1 := by linarith [hp.2, hr1]
      have hpos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2, hr1]
      have hEq : (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - p ^ 2) := by
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
      rw [hEq]
      exact Real.hasDerivAt_arcsin hp1 hp2
    have hint : IntervalIntegrable (fun p : ℝ => (1 - p ^ 2) ^ (-(1 / 2 : ℝ))) volume (-r) r :=
      hcont.intervalIntegrable_of_Icc (by linarith)
    have hftc : ∫ p in (-r)..r, (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) =
        Real.arcsin r - Real.arcsin (-r) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hle_pi : ∫ p in (-r)..r, (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) ≤ Real.pi := by
      rw [hftc]; linarith [Real.arcsin_le_pi_div_two r, Real.neg_pi_div_two_le_arcsin (-r)]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun p hp =>
          Real.rpow_nonneg (by nlinarith [hp.1, hp.2, hr1]) _),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    exact ENNReal.ofReal_le_ofReal hle_pi
  refine lt_of_le_of_lt ?_ (hlint_le.trans_lt ENNReal.ofReal_lt_top)
  refine setLIntegral_mono' measurableSet_Ioo fun p hp => ?_
  have hpos : 0 ≤ (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by nlinarith [hp.1, hp.2]) _
  rw [Real.eNorm_eq_ofReal hpos]

/-- Continuous functions are uniformly bounded on the compact closed ball of radius 2. -/
lemma exists_bound_ball_two {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)),
      (∀ i, ‖x i‖ ≤ 2) → |g x| ≤ M := by
  let K : Set (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) :=
    Set.univ.pi fun _ => closedBall 0 2
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 2
  have hKne : K.Nonempty := ⟨0, fun i _ => by simp⟩
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne (continuous_abs.comp hg).continuousOn
  refine ⟨|g x₀|, abs_nonneg _, fun x hx => ?_⟩
  exact hx₀ (fun i _ => by simpa [mem_closedBall_zero_iff] using hx i)

/-- Unit cube `(0, 1)^k` has Lebesgue measure 1. -/
lemma volume_unitCube_eq_one (k : ℕ) :
    (volume : Measure (Fin k → ℝ)) (Set.univ.pi fun _ : Fin k => Ioo (0 : ℝ) 1) = 1 := by
  rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
    from rfl, Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- Thin-shell limit along `ε k = (k + 1)⁻¹` for continuous `g ≥ 0` on `(ℝ^{m+2})^{m+2}`. -/
theorem tendsto_lhs_thinShell {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    Tendsto
      (fun k : ℕ =>
        (((ε k) ^ (m + 2))⁻¹) *
          (∫⁻ x : Fin (m + 2) → E,
            ({x | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
              (fun x => ENNReal.ofReal (g x)) x).toReal)
      atTop
      (𝓝 (∫ w : Fin (m + 2) → sphere (0 : E) 1, g (fun i => (w i).1)
        ∂Measure.pi (fun _ => (volume : Measure E).toSphere))) := by
  intro E ε
  obtain ⟨M, hM0, hM⟩ := exists_bound_ball_two hg
  let σE : Measure (Fin (m + 2) → sphere (0 : E) 1) :=
    Measure.pi fun _ => (volume : Measure E).toSphere
  let cube : Set (Fin (m + 2) → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  let μCube : Measure (Fin (m + 2) → ℝ) := (volume : Measure (Fin (m + 2) → ℝ)).restrict cube
  have hμCube_univ : μCube Set.univ = 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_unitCube_eq_one (m + 2)
  have : IsFiniteMeasure σE := inferInstance
  have : IsFiniteMeasure μCube := ⟨by rw [hμCube_univ]; exact ENNReal.one_lt_top⟩
  let ν := σE.prod μCube
  let F : ℕ → (Fin (m + 2) → sphere (0 : E) 1) × (Fin (m + 2) → ℝ) → ℝ := fun k ws =>
    (∏ i : Fin (m + 2), (1 + ε k * ws.2 i) ^ (m + 1)) *
      g (fun i => (1 + ε k * ws.2 i) • (ws.1 i).1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by positivity
  have hε_le : ∀ k : ℕ, ε k ≤ 1 := fun k =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae_cube : ∀ᵐ ws ∂ν, ws.2 ∈ cube := by
    rw [ae_iff]
    have hset : {ws : (Fin (m + 2) → sphere (0 : E) 1) × (Fin (m + 2) → ℝ) | ¬ ws.2 ∈ cube} =
        Set.univ ×ˢ cubeᶜ := by ext ws; simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply hcube_m.compl, Set.compl_inter_self,
      measure_empty, mul_zero]
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    refine (Finset.measurable_prod Finset.univ fun i _ =>
      ((measurable_const.add (measurable_const.mul
        ((measurable_pi_apply i).comp measurable_snd))).pow_const _)).mul ?_
    refine hg.measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    exact (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply i).comp measurable_snd))).smul
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  have hF_bound : ∀ k, ∀ᵐ ws ∂ν, ‖F k ws‖ ≤ (2 : ℝ) ^ ((m + 1) * (m + 2)) * M := fun k => by
    filter_upwards [hae_cube] with ws hws
    have hr : ∀ i : Fin (m + 2), 0 ≤ 1 + ε k * ws.2 i ∧ 1 + ε k * ws.2 i ≤ 2 := fun i => by
      have hi : 0 < ws.2 i ∧ ws.2 i < 1 := hws i (Set.mem_univ i)
      exact ⟨by nlinarith [hε_pos k, hi.1], by nlinarith [hε_le k, hi.2]⟩
    have hprod_le : ∏ i : Fin (m + 2), (1 + ε k * ws.2 i) ^ (m + 1) ≤
        (2 : ℝ) ^ ((m + 1) * (m + 2)) := by
      calc
        ∏ i : Fin (m + 2), (1 + ε k * ws.2 i) ^ (m + 1)
          ≤ ∏ _i : Fin (m + 2), (2 : ℝ) ^ (m + 1) :=
            finset_prod_le_prod_of_nonneg Finset.univ
              (fun i _ => pow_nonneg (hr i).1 (m + 1))
              (fun i _ => pow_le_pow_left₀ (hr i).1 (hr i).2 (m + 1))
        _ = (2 : ℝ) ^ ((m + 1) * (m + 2)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hg_le : g (fun i => (1 + ε k * ws.2 i) • (ws.1 i).1) ≤ M := by
      have hnorm : ∀ i, ‖(1 + ε k * ws.2 i) • (ws.1 i).1‖ ≤ 2 := fun i => by
        rw [norm_smul, Real.norm_of_nonneg (hr i).1, mem_sphere_zero_iff_norm.mp (ws.1 i).2,
          mul_one]
        exact (hr i).2
      exact (le_abs_self _).trans (hM _ hnorm)
    have hF0 : 0 ≤ F k ws := mul_nonneg
      (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).1 _) (hg0 _)
    rw [Real.norm_of_nonneg hF0]
    exact mul_le_mul hprod_le hg_le (hg0 _) (by positivity)
  have hstep : ∀ k : ℕ,
      (((ε k) ^ (m + 2))⁻¹) *
        (∫⁻ x : Fin (m + 2) → E,
          ({x | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
            (fun x => ENNReal.ofReal (g x)) x).toReal =
      ∫ ws, F k ws ∂ν := fun k => by
    have hab : (1 : ℝ) < 1 + ε k := by linarith [hε_pos k]
    rw [lintegral_shell_pi (n := m + 1) (k := m + 2) zero_lt_one hab
      (h := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg.measurable)]
    have hsub : 1 + ε k - 1 = ε k := by ring
    simp_rw [hsub]
    have hset_eq : {s : Fin (m + 2) → ℝ | ∀ i, 0 < s i ∧ s i < 1} = cube := by ext s; simp [cube]
    simp_rw [hset_eq]
    have hmeas_F : Measurable (fun ws => ENNReal.ofReal (F k ws)) :=
      ENNReal.measurable_ofReal.comp (hF_meas k)
    have hl_eq : ∫⁻ w : Fin (m + 2) → sphere (0 : E) 1,
          (∫⁻ s : Fin (m + 2) → ℝ,
            cube.indicator
              (fun s => ENNReal.ofReal ((ε k) ^ (m + 2) * ∏ i, (1 + ε k * s i) ^ (m + 1)) *
                ENNReal.ofReal (g (fun i => (1 + ε k * s i) • (w i).1))) s) ∂σE =
        ENNReal.ofReal ((ε k) ^ (m + 2)) * ∫⁻ ws, ENNReal.ofReal (F k ws) ∂ν := by
      have hfactor : ∀ w : Fin (m + 2) → sphere (0 : E) 1,
          ∫⁻ s : Fin (m + 2) → ℝ,
            cube.indicator
              (fun s => ENNReal.ofReal ((ε k) ^ (m + 2) * ∏ i, (1 + ε k * s i) ^ (m + 1)) *
                ENNReal.ofReal (g (fun i => (1 + ε k * s i) • (w i).1))) s =
          ENNReal.ofReal ((ε k) ^ (m + 2)) * ∫⁻ s, ENNReal.ofReal (F k (w, s)) ∂μCube := fun w => by
        have hmeas_w : Measurable (fun s : Fin (m + 2) → ℝ => ENNReal.ofReal (F k (w, s))) :=
          hmeas_F.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_indicator hcube_m, ← lintegral_const_mul _ hmeas_w]
        refine setLIntegral_congr_fun hcube_m fun s hs => ?_
        have hprod0 : 0 ≤ ∏ i : Fin (m + 2), (1 + ε k * s i) ^ (m + 1) :=
          Finset.prod_nonneg fun i _ =>
            pow_nonneg (by nlinarith [hε_pos k, (hs i (mem_univ i)).1]) _
        rw [ENNReal.ofReal_mul (pow_nonneg (hε_pos k).le _), mul_assoc,
          ← ENNReal.ofReal_mul hprod0]
      simp_rw [hfactor]
      have hmeas_outer : Measurable (fun w : Fin (m + 2) → sphere (0 : E) 1 =>
          ∫⁻ s, ENNReal.ofReal (F k (w, s)) ∂μCube) :=
        hmeas_F.lintegral_prod_right' (ν := μCube)
      rw [lintegral_const_mul _ hmeas_outer, ← lintegral_prod _ hmeas_F.aemeasurable]
    rw [hl_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (hε_pos k).le _),
      ← mul_assoc, inv_mul_cancel₀ (pow_pos (hε_pos k) _).ne', one_mul]
    have hF_nonneg : ∀ᵐ ws ∂ν, 0 ≤ F k ws := by
      filter_upwards [hae_cube] with ws hws
      exact mul_nonneg
        (Finset.prod_nonneg fun i _ =>
          pow_nonneg (by nlinarith [hε_pos k, (hws i (mem_univ i)).1]) _)
        (hg0 _)
    exact (integral_eq_lintegral_of_nonneg_ae hF_nonneg (hF_meas k).aestronglyMeasurable).symm
  simp_rw [hstep]
  have hlim_pt : ∀ᵐ ws ∂ν, Tendsto (fun k => F k ws) atTop (𝓝 (g (fun i => (ws.1 i).1))) := by
    filter_upwards with ws
    have hprod_lim : Tendsto (fun k => ∏ i : Fin (m + 2), (1 + ε k * ws.2 i) ^ (m + 1)) atTop
        (𝓝 (∏ _i : Fin (m + 2), (1 : ℝ) ^ (m + 1))) :=
      tendsto_finsetProd Finset.univ fun i _ => by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (hε_lim.mul (tendsto_const_nhds (x := ws.2 i)))).pow (m + 1)
    have harg_lim : Tendsto (fun k => fun i : Fin (m + 2) => (1 + ε k * ws.2 i) • (ws.1 i).1)
        atTop (𝓝 (fun i : Fin (m + 2) => (ws.1 i).1)) :=
      tendsto_pi_nhds.mpr fun i => by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (hε_lim.mul (tendsto_const_nhds (x := ws.2 i)))).smul
          (tendsto_const_nhds (x := (ws.1 i).1))
    simpa using hprod_lim.mul (hg.continuousAt.tendsto.comp harg_lim)
  have hdct := tendsto_integral_of_dominated_convergence
    (fun _ => (2 : ℝ) ^ ((m + 1) * (m + 2)) * M)
    (fun k => (hF_meas k).aestronglyMeasurable)
    (integrable_const _) hF_bound hlim_pt
  have hlim_eq : ∫ ws, g (fun i => (ws.1 i).1) ∂ν =
      ∫ w : Fin (m + 2) → sphere (0 : E) 1, g (fun i => (w i).1) ∂σE := by
    have hint : Integrable (fun ws : (Fin (m + 2) → sphere (0 : E) 1) × (Fin (m + 2) → ℝ) =>
        g (fun i => (ws.1 i).1)) ν := by
      refine Integrable.of_bound
        ((hg.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).comp
          continuous_fst).aestronglyMeasurable M (Eventually.of_forall fun ws => ?_)
      rw [Real.norm_eq_abs]
      exact hM _ fun i => by rw [mem_sphere_zero_iff_norm.mp (ws.1 i).2]; norm_num
    rw [integral_prod _ hint]
    simp_rw [integral_const, smul_eq_mul, Measure.real, hμCube_univ, ENNReal.toReal_one, one_mul]
  rwa [hlim_eq] at hdct

/-- Uniform pointwise algebraic bound for the interior thin-shell Blaschke–Petkantschin integrand
on `p ∈ (-1, 1)` valid for all dimensions `m ≥ 0`. -/
lemma interior_integrand_bound {m : ℕ} {p ε : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (s : Fin (m + 2) → ℝ) (hs : ∀ i, 0 < s i ∧ s i < 1) :
    let a := Real.sqrt (1 - p ^ 2)
    let b := Real.sqrt ((1 + ε) ^ 2 - p ^ 2)
    let ρ : Fin (m + 2) → ℝ := fun i => a + (b - a) * s i
    ((b - a) / ε) ^ (m + 2) * (∏ i : Fin (m + 2), (ρ i) ^ m) *
        |(simplexEdgeMatrix (fun i => ρ i • (v i).1.ofLp)).det| ≤
      ((m + 1).factorial : ℝ) * (2 : ℝ) ^ ((m + 1) ^ 2 + m) * (3 : ℝ) ^ (m + 2) *
        (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := by
  intro a b ρ
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp2
  have hb_gt : a < b := Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε0])
  have hb0 : 0 < b := lt_trans ha0 hb_gt
  have hba0 : 0 < b - a := sub_pos.mpr hb_gt
  have hb_le2 : b ≤ 2 := by
    have h1 : (1 + ε) ^ 2 - p ^ 2 ≤ 4 := by nlinarith [hε0, hε1, sq_nonneg p]
    calc
      b ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hba_diff : (b + a) * (b - a) = ε * (2 + ε) := by
    have h1 : (b + a) * (b - a) = b ^ 2 - a ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by nlinarith [hp2, hε0]), Real.sq_sqrt hp2.le]; ring
  have hba_le : (b - a) / ε ≤ 3 / a := by
    rw [div_le_div_iff₀ hε0 ha0]
    have h1 : a * (b - a) ≤ (b + a) * (b - a) := by nlinarith [hb0, hba0]
    nlinarith [hba_diff, hε1]
  have hbba_le : b * (b - a) / ε ≤ 3 := by
    rw [div_le_iff₀ hε0]
    have h1 : b * (b - a) ≤ (b + a) * (b - a) := by nlinarith [ha0, hba0]
    nlinarith [hba_diff, hε1]
  have hρ_le : ∀ i : Fin (m + 2), 0 ≤ ρ i ∧ ρ i ≤ b := fun i =>
    ⟨by nlinarith [ha0, hba0, (hs i).1], by nlinarith [hba0, (hs i).2]⟩
  have hprod_le : ∏ i : Fin (m + 2), (ρ i) ^ m ≤ b ^ (m * (m + 2)) := by
    calc
      ∏ i : Fin (m + 2), (ρ i) ^ m
        ≤ ∏ _i : Fin (m + 2), b ^ m :=
          finset_prod_le_prod_of_nonneg Finset.univ
            (fun i _ => pow_nonneg (hρ_le i).1 m)
            (fun i _ => pow_le_pow_left₀ (hρ_le i).1 (hρ_le i).2 m)
      _ = b ^ (m * (m + 2)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hdet_le : |(simplexEdgeMatrix (fun i => ρ i • (v i).1.ofLp)).det| ≤
      ((m + 1).factorial : ℝ) * (2 * b) ^ (m + 1) := by
    refine abs_det_simplexEdgeMatrix_le hb0.le _ fun i j => ?_
    change |ρ i * (v i).1.ofLp j| ≤ b
    rw [abs_mul, abs_of_nonneg (hρ_le i).1]
    have hvj : |(v i).1.ofLp j| ≤ 1 := by
      calc
        |(v i).1.ofLp j| ≤ ‖(v i).1‖ := abs_coord_le_norm_euclidean (v i).1 j
        _ = 1 := mem_sphere_zero_iff_norm.mp (v i).2
    nlinarith [hρ_le i]
  have ha_rpow : a⁻¹ = (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hp2.le, ← Real.sqrt_eq_rpow]
  calc
    ((b - a) / ε) ^ (m + 2) * (∏ i : Fin (m + 2), (ρ i) ^ m) *
        |(simplexEdgeMatrix (fun i => ρ i • (v i).1.ofLp)).det|
      ≤ ((b - a) / ε) ^ (m + 2) * b ^ (m * (m + 2)) *
          (((m + 1).factorial : ℝ) * (2 * b) ^ (m + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hdet_le
          (abs_nonneg _) (by positivity)
    _ = ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) *
          (b ^ (m * (m + 2)) * (b * (b - a) / ε) ^ (m + 1) * ((b - a) / ε)) := by
        rw [mul_pow]
        have hba_split : ((b - a) / ε) ^ (m + 2) = ((b - a) / ε) ^ (m + 1) * ((b - a) / ε) :=
          pow_succ _ _
        have hmul_pow : b ^ (m + 1) * ((b - a) / ε) ^ (m + 1) = (b * (b - a) / ε) ^ (m + 1) := by
          rw [← mul_pow]; congr 1; ring
        calc
          ((b - a) / ε) ^ (m + 2) * b ^ (m * (m + 2)) *
              (((m + 1).factorial : ℝ) * (2 ^ (m + 1) * b ^ (m + 1)))
            = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) *
                (b ^ (m * (m + 2)) * (b ^ (m + 1) * ((b - a) / ε) ^ (m + 1)) *
                  ((b - a) / ε)) := by rw [hba_split]; ring
          _ = _ := by rw [hmul_pow]
    _ ≤ ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) *
          ((2 : ℝ) ^ (m * (m + 2)) * (3 : ℝ) ^ (m + 1) * (3 / a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hb0.le hb_le2 _)
          (pow_le_pow_left₀ (by positivity) hbba_le _) (by positivity) (by positivity))
          hba_le (by positivity) (by positivity)
    _ = ((m + 1).factorial : ℝ) * (2 : ℝ) ^ ((m + 1) ^ 2 + m) * (3 : ℝ) ^ (m + 2) *
          (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← ha_rpow, div_eq_mul_inv]
        have h2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m * (m + 2)) =
            (2 : ℝ) ^ ((m + 1) ^ 2 + m) := by
          rw [← pow_add]; congr 1; ring
        have h3 : (3 : ℝ) ^ (m + 1) * 3 = (3 : ℝ) ^ (m + 2) := by rw [← pow_succ]
        calc
          ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) *
              ((2 : ℝ) ^ (m * (m + 2)) * (3 : ℝ) ^ (m + 1) * (3 * a⁻¹))
            = ((m + 1).factorial : ℝ) * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m * (m + 2))) *
                ((3 : ℝ) ^ (m + 1) * 3) * a⁻¹ := by ring
          _ = _ := by rw [h2, h3]

end

end ConvexGeom
