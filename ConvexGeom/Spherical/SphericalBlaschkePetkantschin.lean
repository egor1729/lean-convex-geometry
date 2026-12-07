/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.ThinShell

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spherical Blaschke–Petkantschin Formula for Hyperplanes

This module proves the spherical Blaschke–Petkantschin formula for `(m + 2)`-tuples of points on the
unit sphere `S^{m+1} ⊂ ℝ^{m+2}` (`m : ℕ`, ambient dimension `d = m + 2 ≥ 2`), obtained as the
thin-shell limit (`1 < ‖xᵢ‖ < 1 + ε`, `ε ↓ 0`) of the affine Blaschke–Petkantschin formula
`ConvexGeom.lintegral_affineBlaschkePetkantschin`.

## Main statements

* `ConvexGeom.integral_sphericalBlaschkePetkantschin_toSphere`: unnormalized spherical
  Blaschke–Petkantschin formula with respect to `(volume : Measure E).toSphere`:
  $$\int_{(S^{m+1})^{m+2}} g(x)\,d\sigma^{\otimes (m+2)}(x)
    = \frac{1}{2} \int_{S^{m+1}} \int_{-1}^{1} (1 - p^2)^{((m+1)^2 - 2)/2}
      \int_{(S^m)^{m+2}} \bigl|\det(\mathrm{edge}(v))\bigr|
        \, g\bigl(\mathrm{sphericalBPMap}\,u\,p\,v\bigr)
      \,d\sigma_m^{\otimes (m+2)}(v)\,dp\,d\sigma(u).$$
* `ConvexGeom.integral_sphericalBlaschkePetkantschin_sphereProb`: normalized probability-measure
  version for continuous functions `g : (Fin (m + 2) → S^{m+1}) → ℝ` under `sphereProb volume`.

## References

* [R. Schneider and W. Weil, *Stochastic and Integral Geometry*][schneiderweil2008], Theorem 8.2.4.
* [R. E. Miles, *Isotropic random simplices*][miles1971].
-/

open MeasureTheory Set Finset Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology Pointwise

namespace ConvexGeom

public section

/-! ### 1. Cap and Interior Thin-Shell Limits -/

/-- Direct measurability of `y ↦ |(simplexEdgeMatrix y).det|` without `BorelSpace` on `Fin`. -/
private lemma measurable_abs_det_simplexEdgeMatrix (n : ℕ) :
    Measurable (fun y : Fin (n + 1) → Fin n → ℝ => |(simplexEdgeMatrix y).det|) := by
  have heq : (fun y : Fin (n + 1) → Fin n → ℝ => |(simplexEdgeMatrix y).det|) =
      fun y => |∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (y i.succ (σ i) - y 0 (σ i))| := by
    ext y; rw [Matrix.det_apply']; rfl
  rw [heq]
  refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun σ _ => ?_)
  refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => ?_)
  exact ((show Measurable (fun f : Fin n → ℝ => f (σ i)) from measurable_pi_apply (σ i)).comp
      (show Measurable (fun y : Fin (n + 1) → Fin n → ℝ => y i.succ) from
        measurable_pi_apply i.succ)).sub
    ((show Measurable (fun f : Fin n → ℝ => f (σ i)) from measurable_pi_apply (σ i)).comp
      (show Measurable (fun y : Fin (n + 1) → Fin n → ℝ => y 0) from measurable_pi_apply 0))

/-- RHS cap integral (`|p| ≥ 1`) divided by `ε_k^{m+2}` is finite and vanishes as `k → ∞`. -/
private lemma tendsto_rhs_caps_zero {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    let capInt : ℕ → ℝ≥0∞ := fun k =>
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ,
          ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
      ∂(volume : Measure E).toSphere
    (∀ k, capInt k < ⊤) ∧
      Tendsto (fun k => (((ε k) ^ (m + 2))⁻¹) * (capInt k).toReal) atTop (𝓝 0) := by
  intro E ε capInt
  obtain ⟨M, hM0, hM⟩ := exists_bound_ball_two hg
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by positivity
  have hε_le : ∀ k : ℕ, ε k ≤ 1 := fun k =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let C : ℝ := ((volume : Measure E).toSphere.real Set.univ) * 2 *
    ((m + 1).factorial : ℝ) * (2 * Real.sqrt 3) ^ ((m + 1) * (m + 3)) * M
  have hC0 : 0 ≤ C := by positivity
  have hbound : ∀ k : ℕ,
      capInt k ≤ ENNReal.ofReal (C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2)) := by
    intro k
    let R : ℝ := Real.sqrt (3 * ε k)
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    let cubeY : Set (Fin (m + 2) → Fin (m + 1) → ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Icc (-R) R
    have hcubeY_m : MeasurableSet cubeY :=
      MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hvol_cubeY : (volume : Measure (Fin (m + 2) → Fin (m + 1) → ℝ)) cubeY =
        ENNReal.ofReal ((2 * R) ^ ((m + 2) * (m + 1))) := by
      rw [show (volume : Measure (Fin (m + 2) → Fin (m + 1) → ℝ)) =
        Measure.pi (fun _ => (volume : Measure (Fin (m + 1) → ℝ))) from rfl, Measure.pi_pi]
      have hrow : (volume : Measure (Fin (m + 1) → ℝ)) (Set.univ.pi fun _ => Icc (-R) R) =
            ENNReal.ofReal ((2 * R) ^ (m + 1)) := by
        rw [show (volume : Measure (Fin (m + 1) → ℝ)) =
          Measure.pi (fun _ => (volume : Measure ℝ)) from rfl, Measure.pi_pi]
        simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [ENNReal.ofReal_pow (by positivity)]
      simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm (m + 1) (m + 2)]
    let capP : Set ℝ := Icc (-(1 + ε k)) (-1) ∪ Icc 1 (1 + ε k)
    have hcapP_m : MeasurableSet capP := measurableSet_Icc.union measurableSet_Icc
    have hvol_capP : (volume : Measure ℝ) capP ≤ ENNReal.ofReal (2 * ε k) := by
      calc
        volume capP ≤ volume (Icc (-(1 + ε k)) (-1)) + volume (Icc 1 (1 + ε k)) :=
          measure_union_le _ _
        _ = ENNReal.ofReal (ε k) + ENNReal.ofReal (ε k) := by
          simp [Real.volume_Icc]
        _ = ENNReal.ofReal (2 * ε k) := by
          rw [← ENNReal.ofReal_add (hε_pos k).le (hε_pos k).le, two_mul]
    have hpoint : ∀ (u : sphere (0 : E) 1) (p : ℝ), p ∈ (Ioo (-1 : ℝ) 1)ᶜ →
        ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) ≤
          capP.indicator
            (fun _ => ENNReal.ofReal (((m + 1).factorial : ℝ) * (2 * R) ^ (m + 1) * M) *
              ENNReal.ofReal ((2 * R) ^ ((m + 2) * (m + 1)))) p := fun u p hp => by
      by_cases hpc : p ∈ capP
      · rw [indicator_of_mem hpc, ← hvol_cubeY, ← setLIntegral_const,
          ← lintegral_indicator hcubeY_m]
        refine lintegral_mono fun y => ?_
        by_cases hmem : ∀ i, 1 < ‖bpHyperplaneMap u p y i‖ ∧ ‖bpHyperplaneMap u p y i‖ < 1 + ε k
        · have hy_cube : y ∈ cubeY := fun i _ j _ => by
            have hnorm_sq : p ^ 2 + ∑ l : Fin (m + 1), (y i l) ^ 2 < (1 + ε k) ^ 2 := by
              rw [← norm_sq_bpHyperplaneMap u p y i]
              exact sq_lt_sq' (by linarith [norm_nonneg (bpHyperplaneMap u p y i), hε_pos k])
                (hmem i).2
            have hp_ge : 1 ≤ p ^ 2 := by
              rcases hpc with ⟨_, h1⟩ | ⟨h1, _⟩ <;> nlinarith
            have hy_sq : (y i j) ^ 2 ≤ 3 * ε k := by
              have hle_sum : (y i j) ^ 2 ≤ ∑ l : Fin (m + 1), (y i l) ^ 2 :=
                Finset.single_le_sum (fun l _ => sq_nonneg (y i l)) (Finset.mem_univ j)
              nlinarith [hε_pos k, hε_le k]
            have habs : |y i j| ≤ R := by
              have h1 : |y i j| ^ 2 ≤ R ^ 2 := by
                rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hy_sq
              nlinarith [abs_nonneg (y i j), hR0]
            exact abs_le.mp habs
          rw [indicator_of_mem hmem, indicator_of_mem hy_cube,
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdet_le : |(simplexEdgeMatrix y).det| ≤
              ((m + 1).factorial : ℝ) * (2 * R) ^ (m + 1) :=
            abs_det_simplexEdgeMatrix_le hR0 y fun i j =>
              abs_le.mpr (hy_cube i (mem_univ _) j (mem_univ _))
          have hg_le : g (bpHyperplaneMap u p y) ≤ M :=
            (le_abs_self _).trans (hM _ fun i => by linarith [(hmem i).2, hε_le k])
          by_cases h0 : 0 ≤ g (bpHyperplaneMap u p y)
          · exact mul_le_mul hdet_le hg_le h0 (by positivity)
          · have hneg : |(simplexEdgeMatrix y).det| * g (bpHyperplaneMap u p y) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (le_of_not_ge h0)
            exact hneg.trans (by positivity)
        · rw [indicator_of_notMem hmem, mul_zero]; exact zero_le
      · rw [indicator_of_notMem hpc]
        have hp_big : 1 + ε k ≤ |p| := by
          simp only [capP, Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hpc
          simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hp
          rcases hp with hle | hge
          · rcases hpc.1 with hlt | hgt
            · rw [abs_of_nonpos (by linarith)]; linarith
            · linarith
          · rcases hpc.2 with hlt | hgt
            · linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
        have hzero : ∀ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) = 0 := fun y => by
          have hnot : ¬ (∀ i, 1 < ‖bpHyperplaneMap u p y i‖ ∧
              ‖bpHyperplaneMap u p y i‖ < 1 + ε k) := by
            intro h
            have h0 := (h 0).2
            have hsq : (1 + ε k) ^ 2 ≤ ‖bpHyperplaneMap u p y 0‖ ^ 2 := by
              rw [norm_sq_bpHyperplaneMap]
              have hsum0 : 0 ≤ ∑ j : Fin (m + 1), (y 0 j) ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hp2 : (1 + ε k) ^ 2 ≤ p ^ 2 := by
                rw [← sq_abs p]; nlinarith [hε_pos k, hp_big]
              linarith
            nlinarith [norm_nonneg (bpHyperplaneMap u p y 0), hε_pos k]
          rw [indicator_of_notMem hnot, mul_zero]
        simp_rw [hzero, lintegral_zero, le_rfl]
    let B_val : ℝ≥0∞ :=
      ENNReal.ofReal (((m + 1).factorial : ℝ) * (2 * R) ^ (m + 1) * M) *
        ENNReal.ofReal ((2 * R) ^ ((m + 2) * (m + 1)))
    have hinner : ∀ u : sphere (0 : E) 1,
        ∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ,
            ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
              ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                  (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) ≤
          B_val * ENNReal.ofReal (2 * ε k) := fun u => by
      calc
        _ ≤ ∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ, capP.indicator (fun _ => B_val) p :=
            setLIntegral_mono' measurableSet_Ioo.compl (hpoint u)
        _ ≤ ∫⁻ p : ℝ, capP.indicator (fun _ => B_val) p :=
            setLIntegral_le_lintegral _ _
        _ = B_val * volume capP := by rw [lintegral_indicator hcapP_m, setLIntegral_const]
        _ ≤ B_val * ENNReal.ofReal (2 * ε k) := by gcongr
    have halg : ((volume : Measure E).toSphere.real Set.univ) *
        ((((m + 1).factorial : ℝ) * (2 * R) ^ (m + 1) * M) *
          (2 * R) ^ ((m + 2) * (m + 1)) * (2 * ε k)) =
        C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) := by
      have hR_eq : 2 * R = (2 * Real.sqrt 3) * Real.sqrt (ε k) := by
        dsimp only [R]; rw [Real.sqrt_mul (by norm_num)]; ring
      have hpow_sum : (m + 1) + (m + 2) * (m + 1) = (m + 1) * (m + 3) := by ring
      have hsq_eps : (Real.sqrt (ε k)) ^ ((m + 1) * (m + 3)) * (ε k) =
          (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) := by
        have hsplit : (m + 1) * (m + 3) = 2 * (m + 1) + (m + 1) ^ 2 := by ring
        rw [hsplit, pow_add, pow_mul, Real.sq_sqrt (hε_pos k).le]
        ring
      calc
        _ = ((volume : Measure E).toSphere.real Set.univ) * 2 * ((m + 1).factorial : ℝ) * M *
            ((2 * R) ^ (m + 1) * (2 * R) ^ ((m + 2) * (m + 1))) * ε k := by ring
        _ = ((volume : Measure E).toSphere.real Set.univ) * 2 * ((m + 1).factorial : ℝ) * M *
            ((2 * R) ^ ((m + 1) * (m + 3))) * ε k := by rw [← pow_add, hpow_sum]
        _ = ((volume : Measure E).toSphere.real Set.univ) * 2 * ((m + 1).factorial : ℝ) *
            (2 * Real.sqrt 3) ^ ((m + 1) * (m + 3)) * M *
            ((Real.sqrt (ε k)) ^ ((m + 1) * (m + 3)) * ε k) := by
              rw [hR_eq, mul_pow]; ring
        _ = C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) := by
              rw [hsq_eps]; dsimp only [C]; ring
    calc
      capInt k ≤ ∫⁻ _ : sphere (0 : E) 1, (B_val * ENNReal.ofReal (2 * ε k))
            ∂(volume : Measure E).toSphere := lintegral_mono hinner
      _ = (B_val * ENNReal.ofReal (2 * ε k)) * (volume : Measure E).toSphere Set.univ :=
          lintegral_const _
      _ = ENNReal.ofReal ((volume : Measure E).toSphere.real Set.univ *
            ((((m + 1).factorial : ℝ) * (2 * R) ^ (m + 1) * M) *
              (2 * R) ^ ((m + 2) * (m + 1)) * (2 * ε k))) := by
          dsimp only [B_val]
          rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2)) := by
          rw [halg]
  refine ⟨fun k => (hbound k).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hupper_lim : Tendsto (fun k => C * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k => Real.sqrt (ε k)) atTop (𝓝 0) := by
      have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim
      rw [Real.sqrt_zero] at h1
      exact h1
    have hpow : Tendsto (fun k => (Real.sqrt (ε k)) ^ ((m + 1) ^ 2)) atTop (𝓝 0) := by
      have hne : (m + 1) ^ 2 ≠ 0 := by positivity
      have h1 := hsq.pow ((m + 1) ^ 2)
      rw [zero_pow hne] at h1
      exact h1
    simpa using tendsto_const_nhds.mul hpow
  refine squeeze_zero (fun k => mul_nonneg (inv_nonneg.mpr (pow_nonneg (hε_pos k).le _))
    ENNReal.toReal_nonneg) (fun k => ?_) hupper_lim
  have hle : (capInt k).toReal ≤ C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) := by
    calc
      (capInt k).toReal
        ≤ (ENNReal.ofReal (C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hbound k)
      _ = C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) :=
          ENNReal.toReal_ofReal (by positivity)
  calc
    (((ε k) ^ (m + 2))⁻¹) * (capInt k).toReal
      ≤ (((ε k) ^ (m + 2))⁻¹) * (C * (ε k) ^ (m + 2) * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg (hε_pos k).le _))
    _ = C * (Real.sqrt (ε k)) ^ ((m + 1) ^ 2) := by
        have hne : (ε k) ^ (m + 2) ≠ 0 := (pow_pos (hε_pos k) _).ne'
        field_simp

/-- Normalized polar shell integrand for the interior (`p ∈ (-1, 1)`) Blaschke–Petkantschin term. -/
private noncomputable def interiorShellIntegrand {m : ℕ}
    (g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ) (ε : ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ ×
      (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ×
      (Fin (m + 2) → ℝ)) : ℝ :=
  let u := q.1; let p := q.2.1; let v := q.2.2.1; let s := q.2.2.2
  let a := Real.sqrt (1 - p ^ 2)
  let b := Real.sqrt ((1 + ε) ^ 2 - p ^ 2)
  let ρ : Fin (m + 2) → ℝ := fun i => a + (b - a) * s i
  ((b - a) / ε) ^ (m + 2) * (∏ i : Fin (m + 2), (ρ i) ^ m) *
    |(simplexEdgeMatrix (fun i => ρ i • (v i).1.ofLp)).det| *
    g (bpHyperplaneMap u p (fun i => ρ i • (v i).1.ofLp))

private lemma measurable_interiorShellIntegrand {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ} (hg : Continuous g) (ε : ℝ) :
    Measurable (interiorShellIntegrand g ε) := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let α := sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ)
  have hdet_meas := measurable_abs_det_simplexEdgeMatrix (m + 1)
  have hp : Measurable (fun q : α => q.2.1) := measurable_fst.comp measurable_snd
  have ha : Measurable (fun q : α => Real.sqrt (1 - q.2.1 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hp.pow_const 2))
  have hb : Measurable (fun q : α => Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hp.pow_const 2))
  have hρ : ∀ i : Fin (m + 2), Measurable (fun q : α =>
      Real.sqrt (1 - q.2.1 ^ 2) +
        (Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) :=
    fun i => ha.add ((hb.sub ha).mul
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hy : Measurable (fun q : α => fun i : Fin (m + 2) =>
      (Real.sqrt (1 - q.2.1 ^ 2) +
        (Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) •
        (q.2.2.1 i).1.ofLp) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => (hρ i).mul ?_
    exact ((EuclideanSpace.proj j).continuous.measurable.comp measurable_subtype_coe).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h1 : Measurable (fun q : α =>
      ((Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) / ε) ^ (m + 2)) :=
    (((hb.sub ha).div_const _).pow_const _)
  have h2 : Measurable (fun q : α => ∏ i : Fin (m + 2),
      (Real.sqrt (1 - q.2.1 ^ 2) +
        (Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) ^ m) :=
    Finset.measurable_prod Finset.univ fun i _ => (hρ i).pow_const m
  have h3 : Measurable (fun q : α => |(simplexEdgeMatrix (fun i =>
      (Real.sqrt (1 - q.2.1 ^ 2) +
        (Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) •
        (q.2.2.1 i).1.ofLp)).det|) := hdet_meas.comp hy
  have h4 : Measurable (fun q : α => g (bpHyperplaneMap q.1 q.2.1 (fun i =>
      (Real.sqrt (1 - q.2.1 ^ 2) +
        (Real.sqrt ((1 + ε) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) •
        (q.2.2.1 i).1.ofLp))) :=
    hg.measurable.comp (measurable_bpHyperplaneMap.comp
      (measurable_fst.prodMk (hp.prodMk hy)))
  exact ((h1.mul h2).mul h3).mul h4

private lemma bpHyperplaneMap_shell_iff {m : ℕ}
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p ε : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε) (y : Fin (m + 2) → Fin (m + 1) → ℝ) :
    (∀ i, 1 < ‖bpHyperplaneMap u p y i‖ ∧ ‖bpHyperplaneMap u p y i‖ < 1 + ε) ↔
      (∀ i, Real.sqrt (1 - p ^ 2) < ‖WithLp.toLp 2 (y i)‖ ∧
        ‖WithLp.toLp 2 (y i)‖ < Real.sqrt ((1 + ε) ^ 2 - p ^ 2)) := by
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  set a := Real.sqrt (1 - p ^ 2)
  set b := Real.sqrt ((1 + ε) ^ 2 - p ^ 2)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp2
  have hab : a < b := Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε])
  have ha2 : a ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hp2.le
  have hb2 : b ^ 2 = (1 + ε) ^ 2 - p ^ 2 := Real.sq_sqrt (by nlinarith [hp2, hε])
  refine forall_congr' fun i => ?_
  have hnorm_z : ‖(WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 =
      ∑ j : Fin (m + 1), (y i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hnorm_bp : ‖bpHyperplaneMap u p y i‖ ^ 2 =
      p ^ 2 + ‖(WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
    rw [norm_sq_bpHyperplaneMap, hnorm_z]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 1 < ‖bpHyperplaneMap u p y i‖ ^ 2 := by nlinarith
    have h2' : ‖bpHyperplaneMap u p y i‖ ^ 2 < (1 + ε) ^ 2 := by
      nlinarith [norm_nonneg (bpHyperplaneMap u p y i), hε]
    exact ⟨by nlinarith [norm_nonneg (WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin (m + 1))), ha0],
      by nlinarith [norm_nonneg (WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin (m + 1))), ha0, hab]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [norm_nonneg (bpHyperplaneMap u p y i), ha0],
      by nlinarith [norm_nonneg (bpHyperplaneMap u p y i), ha0, hab, hε]⟩

private lemma interiorShell_pointwise_eq {m : ℕ}
    (g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p ε : ℝ}
    (hp : p ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, 0 < s i ∧ s i < 1) :
    let a := Real.sqrt (1 - p ^ 2)
    let b := Real.sqrt ((1 + ε) ^ 2 - p ^ 2)
    ENNReal.ofReal ((b - a) ^ (m + 2) *
        ∏ i : Fin (m + 2), (a + (b - a) * s i) ^ m) *
      (ENNReal.ofReal |(simplexEdgeMatrix
          (fun i => ((a + (b - a) * s i) • (v i).1).ofLp)).det| *
        ENNReal.ofReal (g (bpHyperplaneMap u p
          (fun i => ((a + (b - a) * s i) • (v i).1).ofLp)))) =
      ENNReal.ofReal (ε ^ (m + 2)) *
        ENNReal.ofReal (interiorShellIntegrand g ε (u, p, v, s)) := by
  intro a b
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp2
  have hab : a < b := Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε])
  have hba0 : 0 < b - a := sub_pos.mpr hab
  have hρ0 : ∀ i, 0 ≤ a + (b - a) * s i := fun i => by nlinarith [ha0, hba0, (hs i).1]
  have hprod0 : 0 ≤ ∏ i : Fin (m + 2), (a + (b - a) * s i) ^ m :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hρ0 i) _
  have hdiv_eq : (b - a) ^ (m + 2) = ε ^ (m + 2) * ((b - a) / ε) ^ (m + 2) := by
    rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
  dsimp only [interiorShellIntegrand]
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hba0.le _) hprod0),
    ← ENNReal.ofReal_mul (pow_nonneg hε.le _)]
  congr 1
  have hsmul_eq : (fun i : Fin (m + 2) => ((a + (b - a) * s i) • (v i).1).ofLp) =
      (fun i : Fin (m + 2) => (a + (b - a) * s i) • (v i).1.ofLp) := by
    ext i j; simp
  rw [hsmul_eq, hdiv_eq]
  ring

private lemma lintegral_interior_y_to_shell {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    let a := Real.sqrt (1 - p ^ 2)
    let b := Real.sqrt ((1 + ε) ^ 2 - p ^ 2)
    let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
      Measure.pi fun _ => (volume : Measure F).toSphere
    let cube : Set (Fin (m + 2) → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
    ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
        ENNReal.ofReal |(simplexEdgeMatrix y).det| *
          ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε}).indicator
            (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) =
      ∫⁻ v : Fin (m + 2) → sphere (0 : F) 1,
        (∫⁻ s in cube,
          ENNReal.ofReal ((b - a) ^ (m + 2) *
              ∏ i : Fin (m + 2), (a + (b - a) * s i) ^ m) *
            (ENNReal.ofReal |(simplexEdgeMatrix
                (fun i => ((a + (b - a) * s i) • (v i).1).ofLp)).det| *
              ENNReal.ofReal (g (bpHyperplaneMap u p
                (fun i => ((a + (b - a) * s i) • (v i).1).ofLp))))) ∂σF := by
  intro E F a b σF cube
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hdet_meas := measurable_abs_det_simplexEdgeMatrix (m + 1)
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp2
  have hab : a < b := Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε])
  let eToLp : (Fin (m + 2) → Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 2) → F) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hmpToLp : MeasurePreserving eToLp volume volume :=
    volume_preserving_pi fun _ => PiLp.volume_preserving_toLp (Fin (m + 1))
  let hF_fn : (Fin (m + 2) → F) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal |(simplexEdgeMatrix (fun i => (z i).ofLp)).det| *
      ENNReal.ofReal (g (bpHyperplaneMap u p (fun i => (z i).ofLp)))
  have hhF_meas : Measurable hF_fn := by
    have hofLp : Measurable (fun z : Fin (m + 2) → F => fun i => (z i).ofLp) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (EuclideanSpace.proj j).continuous.measurable.comp (measurable_pi_apply i)
    exact (ENNReal.measurable_ofReal.comp (hdet_meas.comp hofLp)).mul
      (ENNReal.measurable_ofReal.comp (hg.measurable.comp
        (measurable_bpHyperplaneMap.comp
          (measurable_const.prodMk (measurable_const.prodMk hofLp)))))
  have hrew : ∀ y : Fin (m + 2) → Fin (m + 1) → ℝ,
      ENNReal.ofReal |(simplexEdgeMatrix y).det| *
          ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε}).indicator
            (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) =
        ({z : Fin (m + 2) → F | ∀ i, a < ‖z i‖ ∧ ‖z i‖ < b}).indicator hF_fn (eToLp y) := by
    intro y
    have hiff := bpHyperplaneMap_shell_iff u hp hε y
    have heToLp_eq : ∀ i, eToLp y i = WithLp.toLp 2 (y i) := fun _ => rfl
    have heToLp_ofLp : (fun i => (eToLp y i).ofLp) = y := by
      ext i j; rw [heToLp_eq i]
    by_cases h : ∀ i, 1 < ‖bpHyperplaneMap u p y i‖ ∧ ‖bpHyperplaneMap u p y i‖ < 1 + ε
    · have h' : eToLp y ∈ {z : Fin (m + 2) → F | ∀ i, a < ‖z i‖ ∧ ‖z i‖ < b} := by
        simpa [heToLp_eq, a, b] using hiff.mp h
      rw [indicator_of_mem h, indicator_of_mem h']
      dsimp only [hF_fn]
      rw [heToLp_ofLp]
    · have h' : eToLp y ∉ {z : Fin (m + 2) → F | ∀ i, a < ‖z i‖ ∧ ‖z i‖ < b} := by
        intro hm; exact h (hiff.mpr (by simpa [heToLp_eq, a, b] using hm))
      rw [indicator_of_notMem h, indicator_of_notMem h', mul_zero]
  rw [lintegral_congr hrew, hmpToLp.lintegral_comp_emb eToLp.measurableEmbedding
    (fun z => ({z' : Fin (m + 2) → F | ∀ i, a < ‖z' i‖ ∧ ‖z' i‖ < b}).indicator hF_fn z),
    lintegral_shell_pi (n := m) (k := m + 2) ha0 hab hhF_meas]
  have hset_eq : {s : Fin (m + 2) → ℝ | ∀ i, 0 < s i ∧ s i < 1} = cube := by
    ext s; simp [cube]
  refine lintegral_congr fun v => ?_
  rw [hset_eq, lintegral_indicator hcube_m]

private lemma lintegral_interior_inner_eq_prod {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
      Measure.pi fun _ => (volume : Measure F).toSphere
    let cube : Set (Fin (m + 2) → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
    let μCube : Measure (Fin (m + 2) → ℝ) := (volume : Measure (Fin (m + 2) → ℝ)).restrict cube
    ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
        ENNReal.ofReal |(simplexEdgeMatrix y).det| *
          ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε}).indicator
            (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) =
      ENNReal.ofReal (ε ^ (m + 2)) *
        ∫⁻ vs, ENNReal.ofReal (interiorShellIntegrand g ε (u, p, vs.1, vs.2))
          ∂(σF.prod μCube) := by
  intro E F σF cube μCube
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hμCube_univ : μCube Set.univ = 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_unitCube_eq_one (m + 2)
  have : IsFiniteMeasure σF := inferInstance
  have : IsFiniteMeasure μCube := ⟨by rw [hμCube_univ]; exact ENNReal.one_lt_top⟩
  have hG_meas := measurable_interiorShellIntegrand hg ε
  let Φ : (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) → ℝ≥0∞ :=
    fun vs => ENNReal.ofReal (interiorShellIntegrand g ε (u, p, vs.1, vs.2))
  have hmeas_vs : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp hG_meas).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hmeas_s : ∀ v : Fin (m + 2) → sphere (0 : F) 1,
      Measurable (fun s : Fin (m + 2) → ℝ => Φ (v, s)) := fun v =>
    hmeas_vs.comp (measurable_const.prodMk measurable_id)
  have hstep1 := lintegral_interior_y_to_shell hg hε u hp
  have hstep2 :
      ∫⁻ v : Fin (m + 2) → sphere (0 : F) 1,
        (∫⁻ s in cube,
          ENNReal.ofReal ((Real.sqrt ((1 + ε) ^ 2 - p ^ 2) - Real.sqrt (1 - p ^ 2)) ^ (m + 2) *
              ∏ i : Fin (m + 2),
                (Real.sqrt (1 - p ^ 2) +
                  (Real.sqrt ((1 + ε) ^ 2 - p ^ 2) - Real.sqrt (1 - p ^ 2)) * s i) ^ m) *
            (ENNReal.ofReal |(simplexEdgeMatrix
                (fun i => ((Real.sqrt (1 - p ^ 2) +
                  (Real.sqrt ((1 + ε) ^ 2 - p ^ 2) - Real.sqrt (1 - p ^ 2)) * s i) •
                    (v i).1).ofLp)).det| *
              ENNReal.ofReal (g (bpHyperplaneMap u p
                (fun i => ((Real.sqrt (1 - p ^ 2) +
                  (Real.sqrt ((1 + ε) ^ 2 - p ^ 2) - Real.sqrt (1 - p ^ 2)) * s i) •
                    (v i).1).ofLp))))) ∂σF =
      ∫⁻ v : Fin (m + 2) → sphere (0 : F) 1,
        (ENNReal.ofReal (ε ^ (m + 2)) * ∫⁻ s, Φ (v, s) ∂μCube) ∂σF := by
    refine lintegral_congr fun v => ?_
    rw [← lintegral_const_mul _ (hmeas_s v)]
    exact setLIntegral_congr_fun hcube_m fun s hs =>
      interiorShell_pointwise_eq g u hp hε v (fun i => hs i (mem_univ i))
  have hstep3 :
      ∫⁻ v : Fin (m + 2) → sphere (0 : F) 1,
        (ENNReal.ofReal (ε ^ (m + 2)) * ∫⁻ s, Φ (v, s) ∂μCube) ∂σF =
      ENNReal.ofReal (ε ^ (m + 2)) * ∫⁻ vs, Φ vs ∂(σF.prod μCube) := by
    rw [lintegral_const_mul _ (hmeas_vs.lintegral_prod_right' (ν := μCube)),
      ← lintegral_prod _ hmeas_vs.aemeasurable]
  exact hstep1.trans (hstep2.trans hstep3)

private lemma lintegral_interior_eq_prod {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    let σE1 : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
    let μP : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
      Measure.pi fun _ => (volume : Measure F).toSphere
    let cube : Set (Fin (m + 2) → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
    let μCube : Measure (Fin (m + 2) → ℝ) := (volume : Measure (Fin (m + 2) → ℝ)).restrict cube
    ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ p in Ioo (-1 : ℝ) 1,
          ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y)) ∂σE1 =
      ENNReal.ofReal (ε ^ (m + 2)) *
        ∫⁻ q, ENNReal.ofReal (interiorShellIntegrand g ε q)
          ∂(σE1.prod (μP.prod (σF.prod μCube))) := by
  intro E F σE1 μP σF cube μCube
  have hμCube_univ : μCube Set.univ = 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_unitCube_eq_one (m + 2)
  have : IsFiniteMeasure σE1 := inferInstance
  have : IsFiniteMeasure μP :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure σF := inferInstance
  have : IsFiniteMeasure μCube := ⟨by rw [hμCube_univ]; exact ENNReal.one_lt_top⟩
  have hG_meas := measurable_interiorShellIntegrand hg ε
  have houter : ∀ u : sphere (0 : E) 1,
      ∫⁻ p in Ioo (-1 : ℝ) 1,
          ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y) =
        ENNReal.ofReal (ε ^ (m + 2)) *
          ∫⁻ r, ENNReal.ofReal (interiorShellIntegrand g ε (u, r.1, r.2.1, r.2.2))
            ∂(μP.prod (σF.prod μCube)) := by
    intro u
    rw [setLIntegral_congr_fun measurableSet_Ioo fun p hp =>
      lintegral_interior_inner_eq_prod hg hε u hp]
    have hmeas_r : Measurable
        (fun r : ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) =>
          ENNReal.ofReal (interiorShellIntegrand g ε (u, r.1, r.2.1, r.2.2))) :=
      (ENNReal.measurable_ofReal.comp hG_meas).comp
        (measurable_const.prodMk
          (measurable_fst.prodMk
            ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
    rw [lintegral_const_mul _ (hmeas_r.lintegral_prod_right' (ν := σF.prod μCube)),
      ← lintegral_prod _ hmeas_r.aemeasurable]
  have hmeas_q : Measurable
      (fun q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) =>
        ENNReal.ofReal (interiorShellIntegrand g ε q)) := ENNReal.measurable_ofReal.comp hG_meas
  simp_rw [houter]
  rw [lintegral_const_mul _
    (hmeas_q.lintegral_prod_right' (ν := μP.prod (σF.prod μCube))),
    ← lintegral_prod _ hmeas_q.aemeasurable]

private lemma tendsto_interiorShellIntegrand {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ} (hg : Continuous g)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1} {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1)
    (v : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (s : Fin (m + 2) → ℝ) :
    Tendsto (fun k => interiorShellIntegrand g (ε k) (u, p, v, s)) atTop
      (𝓝 ((1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
        |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v))) := by
  have hdet_cont := continuous_abs_det_simplexEdgeMatrix (m + 1)
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  set a := Real.sqrt (1 - p ^ 2)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp2
  have hb_lim : Tendsto (fun k => Real.sqrt ((1 + ε k) ^ 2 - p ^ 2)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun k => (1 + ε k) ^ 2 - p ^ 2) atTop (𝓝 (1 - p ^ 2)) := by
      have hadd : Tendsto (fun k => (1 : ℝ) + ε k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε_lim
      simpa using (hadd.pow 2).sub (tendsto_const_nhds (x := p ^ 2))
    exact Real.continuous_sqrt.continuousAt.tendsto.comp h1
  have hba_div_lim : Tendsto (fun k =>
      (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) / ε k) atTop (𝓝 a⁻¹) := by
    have hrew : ∀ k, (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) / ε k =
        (2 + ε k) / (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) + a) := fun k => by
      set b := Real.sqrt ((1 + ε k) ^ 2 - p ^ 2)
      have hba_pos : 0 < b + a := by linarith [Real.sqrt_nonneg ((1 + ε k) ^ 2 - p ^ 2), ha0]
      have hdiff : (b + a) * (b - a) = ε k * (2 + ε k) := by
        have hsq : (b + a) * (b - a) = b ^ 2 - a ^ 2 := by ring
        rw [hsq, Real.sq_sqrt (by nlinarith [hp2, hε_pos k]), Real.sq_sqrt hp2.le]; ring
      rw [div_eq_div_iff (hε_pos k).ne' hba_pos.ne']
      linarith
    simp_rw [hrew]
    have hnum : Tendsto (fun k => 2 + ε k) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hε_lim
    have hden : Tendsto (fun k => Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) + a) atTop (𝓝 (2 * a)) := by
      simpa [two_mul] using hb_lim.add (tendsto_const_nhds (x := a))
    have hdiv := hnum.div hden (by positivity)
    have h2a : (2 : ℝ) / (2 * a) = a⁻¹ := by field_simp
    rwa [h2a] at hdiv
  have hρ_lim : ∀ i : Fin (m + 2), Tendsto (fun k =>
      a + (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) atTop (𝓝 a) := fun i => by
    have hsub : Tendsto (fun k => Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) atTop (𝓝 0) := by
      simpa using hb_lim.sub (tendsto_const_nhds (x := a))
    have hmul : Tendsto (fun k => (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) atTop (𝓝 0) := by
      simpa using hsub.mul (tendsto_const_nhds (x := s i))
    simpa using (tendsto_const_nhds (x := a)).add hmul
  have hprod_lim : Tendsto (fun k => ∏ i : Fin (m + 2),
      (a + (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) ^ m) atTop
      (𝓝 (a ^ (m * (m + 2)))) := by
    have h1 := tendsto_finsetProd Finset.univ fun i _ => (hρ_lim i).pow m
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using h1
  have hy_lim : Tendsto (fun k => fun i : Fin (m + 2) =>
      (a + (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) • (v i).1.ofLp) atTop
      (𝓝 (fun i : Fin (m + 2) => a • (v i).1.ofLp)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (hρ_lim i).mul tendsto_const_nhds
  have hdet_lim : Tendsto (fun k => |(simplexEdgeMatrix (fun i =>
      (a + (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) • (v i).1.ofLp)).det|) atTop
      (𝓝 (a ^ (m + 1) * |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det|)) := by
    have h1 := hdet_cont.continuousAt.tendsto.comp hy_lim
    have hsmul_det : |(simplexEdgeMatrix (fun i => a • (v i).1.ofLp)).det| =
        a ^ (m + 1) * |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| := by
      have hmat : simplexEdgeMatrix (fun i => a • (v i).1.ofLp) =
          a • simplexEdgeMatrix (fun i => (v i).1.ofLp) := by
        ext j k; simp [simplexEdgeMatrix_apply, mul_sub]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg ha0.le _)]
    rwa [hsmul_det] at h1
  have hg_lim : Tendsto (fun k => g (bpHyperplaneMap u p (fun i =>
      (a + (Real.sqrt ((1 + ε k) ^ 2 - p ^ 2) - a) * s i) • (v i).1.ofLp))) atTop
      (𝓝 (g (sphericalBPMap u p v))) :=
    (hg.comp (continuous_bpHyperplaneMap_y u p)).continuousAt.tendsto.comp hy_lim
  have hcomb := (((hba_div_lim.pow (m + 2)).mul hprod_lim).mul hdet_lim).mul hg_lim
  have hpow_eq : (a⁻¹) ^ (m + 2) * a ^ (m * (m + 2)) *
      (a ^ (m + 1) * |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det|) *
      g (sphericalBPMap u p v) =
      (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
        |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v) := by
    have ha_eq : (a⁻¹) ^ (m + 2) * a ^ (m * (m + 2)) * a ^ (m + 1) =
        (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) := by
      dsimp only [a]
      rw [inv_pow, Real.sqrt_eq_rpow]
      have h1 : ∀ k : ℕ, ((1 - p ^ 2) ^ (1 / 2 : ℝ)) ^ k =
          (1 - p ^ 2) ^ ((k : ℝ) / 2) := fun k => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp2.le]; ring_nf
      rw [h1, h1, h1, ← Real.rpow_neg hp2.le, ← Real.rpow_add hp2, ← Real.rpow_add hp2]
      congr 1; push_cast; ring
    calc
      (a⁻¹) ^ (m + 2) * a ^ (m * (m + 2)) *
          (a ^ (m + 1) * |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det|) *
          g (sphericalBPMap u p v)
        = ((a⁻¹) ^ (m + 2) * a ^ (m * (m + 2)) * a ^ (m + 1)) *
            |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v) := by
              ring
      _ = _ := by rw [ha_eq]
  rwa [hpow_eq] at hcomb

/-- RHS interior integral (`p ∈ (-1, 1)`) divided by `ε_k^{m+2}` is finite and converges to the
spherical Blaschke–Petkantschin integral. -/
private lemma tendsto_rhs_interior {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    let intPart : ℕ → ℝ≥0∞ := fun k =>
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ p in Ioo (-1 : ℝ) 1,
          ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
            ENNReal.ofReal |(simplexEdgeMatrix y).det| *
              ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
      ∂(volume : Measure E).toSphere
    (∀ k, intPart k < ⊤) ∧
      Tendsto (fun k => (((ε k) ^ (m + 2))⁻¹) * (intPart k).toReal) atTop
        (𝓝 (∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere))
          ∂volume ∂(volume : Measure E).toSphere)) := by
  intro E F ε intPart
  obtain ⟨M, hM0, hM⟩ := exists_bound_ball_two hg
  let σE1 : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let μP : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
    Measure.pi fun _ => (volume : Measure F).toSphere
  let cube : Set (Fin (m + 2) → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  let μCube : Measure (Fin (m + 2) → ℝ) := (volume : Measure (Fin (m + 2) → ℝ)).restrict cube
  have hμCube_univ : μCube Set.univ = 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_unitCube_eq_one (m + 2)
  have : IsFiniteMeasure σE1 := inferInstance
  have : IsFiniteMeasure μP :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure σF := inferInstance
  have : IsFiniteMeasure μCube := ⟨by rw [hμCube_univ]; exact ENNReal.one_lt_top⟩
  let ν := σE1.prod (μP.prod (σF.prod μCube))
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by positivity
  have hε_le : ∀ k : ℕ, ε k ≤ 1 := fun k =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let G : ℕ → sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) → ℝ :=
    fun k => interiorShellIntegrand g (ε k)
  let G_lim : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) → ℝ :=
    fun q =>
      (1 - q.2.1 ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
        |(simplexEdgeMatrix (fun i => (q.2.2.1 i).1.ofLp)).det| *
        g (sphericalBPMap q.1 q.2.1 q.2.2.1)
  have hG_meas : ∀ k, Measurable (G k) := fun k => measurable_interiorShellIntegrand hg (ε k)
  have hae_ν : ∀ᵐ q ∂ν, q.2.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.2.2 ∈ cube := by
    have hp_ae : ∀ᵐ q ∂ν, q.2.1 ∈ Ioo (-1 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) ×
            (Fin (m + 2) → ℝ) | ¬ q.2.1 ∈ Ioo (-1 : ℝ) 1} =
          Set.univ ×ˢ ((Ioo (-1 : ℝ) 1)ᶜ ×ˢ Set.univ) := by ext q; simp
      rw [hset, Measure.prod_prod, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioo.compl,
        Set.compl_inter_self, measure_empty, zero_mul, mul_zero]
    have hs_ae : ∀ᵐ q ∂ν, q.2.2.2 ∈ cube := by
      rw [ae_iff]
      have hset : {q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) ×
            (Fin (m + 2) → ℝ) | ¬ q.2.2.2 ∈ cube} =
          Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ cubeᶜ)) := by ext q; simp
      rw [hset, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.restrict_apply hcube_m.compl, Set.compl_inter_self, measure_empty, mul_zero,
        mul_zero, mul_zero]
    exact hp_ae.and hs_ae
  let C_int : ℝ :=
    ((m + 1).factorial : ℝ) * (2 : ℝ) ^ ((m + 1) ^ 2 + m) * (3 : ℝ) ^ (m + 2) * M
  let bound : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) → ℝ :=
    fun q => C_int * (1 - q.2.1 ^ 2) ^ (-(1 / 2 : ℝ))
  have hbound_int : Integrable bound ν := by
    have h1 : Integrable (fun p : ℝ => C_int * (1 - p ^ 2) ^ (-(1 / 2 : ℝ))) μP :=
      integrableOn_one_sub_sq_inv_sqrt.const_mul C_int
    have h2 : Integrable (fun r : ℝ × (Fin (m + 2) → sphere (0 : F) 1) × (Fin (m + 2) → ℝ) =>
        C_int * (1 - r.1 ^ 2) ^ (-(1 / 2 : ℝ))) (μP.prod (σF.prod μCube)) :=
      h1.comp_fst (σF.prod μCube)
    exact h2.comp_snd σE1
  have hG_bound : ∀ k, ∀ᵐ q ∂ν, ‖G k q‖ ≤ bound q := fun k => by
    filter_upwards [hae_ν] with q ⟨hp, hs⟩
    have hp2 : 0 < 1 - q.2.1 ^ 2 := by nlinarith [hp.1, hp.2]
    have ha0 : 0 < Real.sqrt (1 - q.2.1 ^ 2) := Real.sqrt_pos.mpr hp2
    have hba0 : 0 < Real.sqrt ((1 + ε k) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε_pos k]))
    have hG0 : 0 ≤ G k q := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ =>
          pow_nonneg (by nlinarith [ha0, hba0, (hs i (mem_univ i)).1]) _))
        (abs_nonneg _)) (hg0 _)
    rw [Real.norm_of_nonneg hG0]
    have hg_le : g (bpHyperplaneMap q.1 q.2.1 (fun i =>
        (Real.sqrt (1 - q.2.1 ^ 2) +
          (Real.sqrt ((1 + ε k) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2)) * q.2.2.2 i) •
          (q.2.2.1 i).1.ofLp)) ≤ M := by
      refine (le_abs_self _).trans (hM _ fun i => ?_)
      set a := Real.sqrt (1 - q.2.1 ^ 2)
      set b := Real.sqrt ((1 + ε k) ^ 2 - q.2.1 ^ 2)
      set ρi := a + (b - a) * q.2.2.2 i
      have hρ0 : 0 ≤ ρi := by nlinarith [ha0, hba0, (hs i (mem_univ i)).1]
      have hρb : ρi ≤ b := by nlinarith [hba0, (hs i (mem_univ i)).2]
      have hsq : ‖bpHyperplaneMap q.1 q.2.1 (fun l =>
          (a + (b - a) * q.2.2.2 l) • (q.2.2.1 l).1.ofLp) i‖ ^ 2 ≤ 4 := by
        rw [norm_sq_bpHyperplaneMap]
        have hsum : ∑ j : Fin (m + 1), (ρi * (q.2.2.1 i).1.ofLp j) ^ 2 = ρi ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
          have hv1 : ∑ j : Fin (m + 1), ((q.2.2.1 i).1.ofLp j) ^ 2 = 1 := by
            have hsq' : ‖(q.2.2.1 i).1‖ ^ 2 = ∑ j : Fin (m + 1), ((q.2.2.1 i).1.ofLp j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
            rw [← hsq', mem_sphere_zero_iff_norm.mp (q.2.2.1 i).2, one_pow]
          rw [hv1, mul_one]
        change q.2.1 ^ 2 + ∑ j : Fin (m + 1), (ρi * (q.2.2.1 i).1.ofLp j) ^ 2 ≤ 4
        rw [hsum]
        have hb2 : b ^ 2 = (1 + ε k) ^ 2 - q.2.1 ^ 2 := Real.sq_sqrt (by nlinarith [hp2, hε_pos k])
        nlinarith [hρ0, hρb, hb2, hε_pos k, hε_le k]
      nlinarith [norm_nonneg (bpHyperplaneMap q.1 q.2.1 (fun l =>
        (a + (b - a) * q.2.2.2 l) • (q.2.2.1 l).1.ofLp) i)]
    have hmain := interior_integrand_bound hp (hε_pos k) (hε_le k) q.2.2.1 q.2.2.2
      (fun i => hs i (mem_univ i))
    calc
      G k q ≤ (((m + 1).factorial : ℝ) * (2 : ℝ) ^ ((m + 1) ^ 2 + m) * (3 : ℝ) ^ (m + 2) *
            (1 - q.2.1 ^ 2) ^ (-(1 / 2 : ℝ))) * M :=
          mul_le_mul hmain hg_le (hg0 _) (by positivity)
      _ = bound q := by dsimp only [bound, C_int]; ring
  have hint_eq : ∀ k : ℕ,
      intPart k = ENNReal.ofReal ((ε k) ^ (m + 2)) * ∫⁻ q, ENNReal.ofReal (G k q) ∂ν :=
    fun k => lintegral_interior_eq_prod hg (hε_pos k)
  have hG_int : ∀ k, Integrable (G k) ν := fun k =>
    hbound_int.mono' (hG_meas k).aestronglyMeasurable (hG_bound k)
  have hfin : ∀ k, intPart k < ⊤ := fun k => by
    rw [hint_eq k]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hle : ∫⁻ q, ENNReal.ofReal (G k q) ∂ν ≤ ∫⁻ q, ‖G k q‖ₑ ∂ν :=
      lintegral_mono fun q => by
        by_cases h0 : 0 ≤ G k q
        · rw [Real.eNorm_eq_ofReal h0]
        · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h0)]; exact zero_le
    exact hle.trans_lt (hG_int k).2
  have hstep : ∀ k : ℕ, (((ε k) ^ (m + 2))⁻¹) * (intPart k).toReal = ∫ q, G k q ∂ν := fun k => by
    rw [hint_eq k, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (hε_pos k).le _),
      ← mul_assoc, inv_mul_cancel₀ (pow_pos (hε_pos k) _).ne', one_mul]
    have hG_nonneg : ∀ᵐ q ∂ν, 0 ≤ G k q := by
      filter_upwards [hae_ν] with q ⟨hp, hs⟩
      have hp2 : 0 < 1 - q.2.1 ^ 2 := by nlinarith [hp.1, hp.2]
      have ha0 : 0 < Real.sqrt (1 - q.2.1 ^ 2) := Real.sqrt_pos.mpr hp2
      have hba0 : 0 < Real.sqrt ((1 + ε k) ^ 2 - q.2.1 ^ 2) - Real.sqrt (1 - q.2.1 ^ 2) :=
        sub_pos.mpr (Real.sqrt_lt_sqrt hp2.le (by nlinarith [hε_pos k]))
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ =>
          pow_nonneg (by nlinarith [ha0, hba0, (hs i (mem_univ i)).1]) _))
        (abs_nonneg _)) (hg0 _)
    exact (integral_eq_lintegral_of_nonneg_ae hG_nonneg (hG_meas k).aestronglyMeasurable).symm
  have hlim_pt : ∀ᵐ q ∂ν, Tendsto (fun k => G k q) atTop (𝓝 (G_lim q)) := by
    filter_upwards [hae_ν] with q ⟨hp, _⟩
    exact tendsto_interiorShellIntegrand hg hε_pos hε_lim hp q.2.2.1 q.2.2.2
  refine ⟨hfin, ?_⟩
  simp_rw [hstep]
  have hdct := tendsto_integral_of_dominated_convergence bound
    (fun k => (hG_meas k).aestronglyMeasurable) hbound_int hG_bound hlim_pt
  have hG_lim_int : Integrable G_lim ν := by
    refine hbound_int.mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hG_meas k).aestronglyMeasurable)
        hlim_pt) ?_
    filter_upwards [hlim_pt, ae_all_iff.mpr hG_bound] with q hq hbd
    exact le_of_tendsto' hq.norm hbd
  have hunpack : ∫ q, G_lim q ∂ν =
      ∫ u : sphere (0 : E) 1,
        ∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            (∫ v : Fin (m + 2) → sphere (0 : F) 1,
              |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v) ∂σF)
        ∂volume ∂σE1 := by
    rw [integral_prod _ hG_lim_int]
    refine integral_congr_ae ?_
    filter_upwards [hG_lim_int.prod_right_ae] with u hu
    rw [integral_prod _ hu]
    refine integral_congr_ae ?_
    filter_upwards [hu.prod_right_ae] with p hp_int
    rw [integral_prod _ hp_int]
    simp_rw [G_lim, integral_const, smul_eq_mul, Measure.real, hμCube_univ, ENNReal.toReal_one,
      one_mul, mul_assoc]
    rw [integral_const_mul]
  rwa [hunpack] at hdct

/-! ### 2. Main Spherical Blaschke–Petkantschin Theorems -/

private lemma integral_sphericalBlaschkePetkantschin_toSphere_of_nonneg {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    ∫ w : Fin (m + 2) → sphere (0 : E) 1, g (fun i => (w i).1)
        ∂Measure.pi (fun _ => (volume : Measure E).toSphere) =
      (2 : ℝ)⁻¹ *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere))
          ∂volume ∂(volume : Measure E).toSphere := by
  intro E F
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hlhs := tendsto_lhs_thinShell hg hg0
  obtain ⟨hcap_fin, hcap_lim⟩ := tendsto_rhs_caps_zero hg
  obtain ⟨hint_fin, hint_lim⟩ := tendsto_rhs_interior hg hg0
  have heq : ∀ k : ℕ,
      (((ε k) ^ (m + 2))⁻¹) *
        (∫⁻ x : Fin (m + 2) → E,
          ({x | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
            (fun x => ENNReal.ofReal (g x)) x).toReal =
      (2 : ℝ)⁻¹ *
        ((((ε k) ^ (m + 2))⁻¹) *
          (∫⁻ u : sphere (0 : E) 1,
            (∫⁻ p in Ioo (-1 : ℝ) 1,
              ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
                ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                  ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                    (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
            ∂(volume : Measure E).toSphere).toReal +
         (((ε k) ^ (m + 2))⁻¹) *
          (∫⁻ u : sphere (0 : E) 1,
            (∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ,
              ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
                ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                  ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                    (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
            ∂(volume : Measure E).toSphere).toReal) := fun k => by
    let shell : Set (Fin (m + 2) → E) := {x | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}
    have hshell_m : MeasurableSet shell := by
      have h1 : shell = Set.univ.pi fun _ => {z : E | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε k} := by
        ext x; simp [shell]
      rw [h1]
      exact MeasurableSet.univ_pi fun _ =>
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const)
    have hf_meas : Measurable (shell.indicator fun x => ENNReal.ofReal (g x)) :=
      (ENNReal.measurable_ofReal.comp hg.measurable).indicator hshell_m
    have hbp := lintegral_affineBlaschkePetkantschin (n := m + 1) hf_meas
    have hmeas_inner : Measurable (fun q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → Fin (m + 1) → ℝ) =>
        ENNReal.ofReal |(simplexEdgeMatrix q.2.2).det| *
          shell.indicator (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap q.1 q.2.1 q.2.2)) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_abs_det_simplexEdgeMatrix (m + 1)).comp
          (measurable_snd.comp measurable_snd))).mul
        (hf_meas.comp measurable_bpHyperplaneMap)
    have hsplit_u : ∀ u : sphere (0 : E) 1,
        (∫⁻ p : ℝ, ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
          ENNReal.ofReal |(simplexEdgeMatrix y).det| *
            shell.indicator (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y)) =
        (∫⁻ p in Ioo (-1 : ℝ) 1, ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
          ENNReal.ofReal |(simplexEdgeMatrix y).det| *
            shell.indicator (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y)) +
        (∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ, ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
          ENNReal.ofReal |(simplexEdgeMatrix y).det| *
            shell.indicator (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y)) := fun u => by
      rw [← lintegral_add_compl _ measurableSet_Ioo]
    have hmeas_int : Measurable (fun u : sphere (0 : E) 1 =>
        ∫⁻ p in Ioo (-1 : ℝ) 1, ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
          ENNReal.ofReal |(simplexEdgeMatrix y).det| *
            shell.indicator (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y)) := by
      let eAssoc : (sphere (0 : E) 1 × ℝ) × (Fin (m + 2) → Fin (m + 1) → ℝ) ≃ᵐ
          sphere (0 : E) 1 × ℝ × (Fin (m + 2) → Fin (m + 1) → ℝ) := MeasurableEquiv.prodAssoc
      have hcur : Measurable (fun r : (sphere (0 : E) 1 × ℝ) × (Fin (m + 2) → Fin (m + 1) → ℝ) =>
          ENNReal.ofReal |(simplexEdgeMatrix r.2).det| *
            shell.indicator (fun x => ENNReal.ofReal (g x))
              (bpHyperplaneMap r.1.1 r.1.2 r.2)) := by
        convert hmeas_inner.comp eAssoc.measurable using 1
        ext ⟨⟨u, p⟩, y⟩; rfl
      exact (hcur.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
        (ν := volume.restrict (Ioo (-1 : ℝ) 1))
    rw [hbp]
    simp_rw [hsplit_u]
    rw [lintegral_add_left hmeas_int, ENNReal.toReal_mul,
      ENNReal.toReal_add (hint_fin k).ne (hcap_fin k).ne]
    have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv]; norm_num
    rw [h2]; ring
  have hrhs : Tendsto (fun k => (2 : ℝ)⁻¹ *
        ((((ε k) ^ (m + 2))⁻¹) *
          (∫⁻ u : sphere (0 : E) 1,
            (∫⁻ p in Ioo (-1 : ℝ) 1,
              ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
                ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                  ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                    (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
            ∂(volume : Measure E).toSphere).toReal +
         (((ε k) ^ (m + 2))⁻¹) *
          (∫⁻ u : sphere (0 : E) 1,
            (∫⁻ p in (Ioo (-1 : ℝ) 1)ᶜ,
              ∫⁻ y : Fin (m + 2) → Fin (m + 1) → ℝ,
                ENNReal.ofReal |(simplexEdgeMatrix y).det| *
                  ({x : Fin (m + 2) → E | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
                    (fun x => ENNReal.ofReal (g x)) (bpHyperplaneMap u p y))
            ∂(volume : Measure E).toSphere).toReal)) atTop
      (𝓝 ((2 : ℝ)⁻¹ *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere))
          ∂volume ∂(volume : Measure E).toSphere)) := by
    have hsum := hint_lim.add hcap_lim
    rw [add_zero] at hsum
    exact (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul hsum
  have hlhs' : Tendsto _ atTop _ := hlhs
  rw [show (fun k => (((ε k) ^ (m + 2))⁻¹) *
        (∫⁻ x : Fin (m + 2) → E,
          ({x | ∀ i, 1 < ‖x i‖ ∧ ‖x i‖ < 1 + ε k}).indicator
            (fun x => ENNReal.ofReal (g x)) x).toReal) = _ from funext heq] at hlhs'
  exact tendsto_nhds_unique hlhs' hrhs

/-- Integrability of the iterated spherical Blaschke–Petkantschin RHS for any continuous `f`. -/
private lemma integrable_sphericalBP_rhs {m : ℕ}
    {f : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ} (hf : Continuous f) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
      Measure.pi fun _ => (volume : Measure F).toSphere
    let σE1 : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
    (∀ u p, Integrable (fun v : Fin (m + 2) → sphere (0 : F) 1 =>
      |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v)) σF) ∧
    (∀ u, IntegrableOn (fun p : ℝ => (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
      ∫ v : Fin (m + 2) → sphere (0 : F) 1,
        |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF)
      (Ioo (-1 : ℝ) 1) volume) ∧
    Integrable (fun u : sphere (0 : E) 1 => ∫ p in Ioo (-1 : ℝ) 1,
      (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
      ∫ v : Fin (m + 2) → sphere (0 : F) 1,
        |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF) σE1 := by
  intro E F σF σE1
  have : IsFiniteMeasure σF := inferInstance
  have : IsFiniteMeasure σE1 := inferInstance
  obtain ⟨Mf, hMf0, hMf⟩ := exists_bound_ball_two hf
  have hdet_cont := continuous_abs_det_simplexEdgeMatrix (m + 1)
  have hdet_meas := measurable_abs_det_simplexEdgeMatrix (m + 1)
  have hdet_le : ∀ v : Fin (m + 2) → sphere (0 : F) 1,
      |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| ≤
        ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) := fun v => by
    simpa using abs_det_simplexEdgeMatrix_le zero_le_one (fun i => (v i).1.ofLp) fun i j => by
      calc
        |(v i).1.ofLp j| ≤ ‖(v i).1‖ := abs_coord_le_norm_euclidean (v i).1 j
        _ = 1 := mem_sphere_zero_iff_norm.mp (v i).2
  have hmeas_all : Measurable (fun q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) =>
      |(simplexEdgeMatrix (fun i => (q.2.2 i).1.ofLp)).det| *
        f (sphericalBPMap q.1 q.2.1 q.2.2)) := by
    have hv : Measurable (fun q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) =>
        fun i : Fin (m + 2) => (q.2.2 i).1.ofLp) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        ((EuclideanSpace.proj j).continuous.measurable.comp measurable_subtype_coe).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hy : Measurable (fun q : sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) =>
        fun i : Fin (m + 2) => Real.sqrt (1 - q.2.1 ^ 2) • (q.2.2 i).1.ofLp) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub ((measurable_fst.comp measurable_snd).pow_const 2))).mul
          (((EuclideanSpace.proj j).continuous.measurable.comp measurable_subtype_coe).comp
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    exact (hdet_meas.comp hv).mul (hf.measurable.comp
      (measurable_bpHyperplaneMap.comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hy))))
  have h1 : ∀ u p, Integrable (fun v : Fin (m + 2) → sphere (0 : F) 1 =>
      |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v)) σF := by
    intro u p
    have hv_c : Continuous (fun v : Fin (m + 2) → sphere (0 : F) 1 =>
        fun i : Fin (m + 2) => (v i).1.ofLp) :=
      continuous_pi fun i => continuous_pi fun j =>
        ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).comp (continuous_apply i)
    exact ((hdet_cont.comp hv_c).mul (hf.comp (continuous_sphericalBPMap_v u p)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow_le : ∀ p ∈ Ioo (-1 : ℝ) 1,
      (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) ≤ (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := fun p hp => by
    have hp0 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hp1 : 1 - p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
    refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1 ?_
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    linarith
  let B : ℝ := ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * Mf * σF.real Set.univ
  have hint_bd : ∀ (u : sphere (0 : E) 1) {p : ℝ}, p ∈ Ioo (-1 : ℝ) 1 →
      ‖(1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
        ∫ v : Fin (m + 2) → sphere (0 : F) 1,
          |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF‖ ≤
        B * (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := fun u p hp => by
    have hp0 : 0 ≤ 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp0 _)]
    have hinner_le : ‖∫ v, |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| *
          f (sphericalBPMap u p v) ∂σF‖ ≤ B := by
      calc
        _ ≤ ∫ v, ‖|(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| *
              f (sphericalBPMap u p v)‖ ∂σF := norm_integral_le_integral_norm _
        _ ≤ ∫ _v, ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * Mf ∂σF := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul (hdet_le v)
            (hMf _ fun i => by rw [norm_sphericalBPMap_eq_one u ⟨hp.1.le, hp.2.le⟩ v i]; norm_num)
            (abs_nonneg _) (by positivity)
        _ = B := by rw [integral_const, smul_eq_mul]; dsimp only [B]; ring
    calc
      _ ≤ (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) * B :=
          mul_le_mul (hpow_le p hp) hinner_le (norm_nonneg _) (Real.rpow_nonneg hp0 _)
      _ = B * (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
  have h2 : ∀ u : sphere (0 : E) 1, IntegrableOn (fun p : ℝ =>
      (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
        ∫ v : Fin (m + 2) → sphere (0 : F) 1,
          |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF)
      (Ioo (-1 : ℝ) 1) volume := fun u => by
    have hm_inner : StronglyMeasurable (fun p : ℝ =>
        ∫ v : Fin (m + 2) → sphere (0 : F) 1,
          |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF) :=
      (hmeas_all.comp
        (measurable_const.prodMk measurable_id)).stronglyMeasurable.integral_prod_right'
    have hm : AEStronglyMeasurable (fun p : ℝ =>
        (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
          ∫ v : Fin (m + 2) → sphere (0 : F) 1,
            |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF)
        (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      (((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).stronglyMeasurable.mul
        hm_inner).aestronglyMeasurable
    refine (integrableOn_one_sub_sq_inv_sqrt.const_mul B).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    exact hint_bd u hp
  have h3 : Integrable (fun u : sphere (0 : E) 1 => ∫ p in Ioo (-1 : ℝ) 1,
      (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
      ∫ v : Fin (m + 2) → sphere (0 : F) 1,
        |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * f (sphericalBPMap u p v) ∂σF) σE1 := by
    let eAssoc : (sphere (0 : E) 1 × ℝ) × (Fin (m + 2) → sphere (0 : F) 1) ≃ᵐ
        sphere (0 : E) 1 × ℝ × (Fin (m + 2) → sphere (0 : F) 1) := MeasurableEquiv.prodAssoc
    have hcur : StronglyMeasurable
        (fun r : (sphere (0 : E) 1 × ℝ) × (Fin (m + 2) → sphere (0 : F) 1) =>
          |(simplexEdgeMatrix (fun i => (r.2 i).1.ofLp)).det| *
            f (sphericalBPMap r.1.1 r.1.2 r.2)) := by
      convert (hmeas_all.comp eAssoc.measurable).stronglyMeasurable using 1
      ext ⟨⟨u, p⟩, v⟩; rfl
    have hsm_up : StronglyMeasurable (fun q : sphere (0 : E) 1 × ℝ =>
        (1 - q.2 ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
          ∫ v, |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| *
            f (sphericalBPMap q.1 q.2 v) ∂σF) :=
      (((continuous_const.sub (continuous_snd.pow 2)).measurable.pow_const _).stronglyMeasurable.mul
        hcur.integral_prod_right')
    have hsm_u : StronglyMeasurable (fun u : sphere (0 : E) 1 =>
        ∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            ∫ v, |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| *
              f (sphericalBPMap u p v) ∂σF) :=
      hsm_up.integral_prod_right' (ν := volume.restrict (Ioo (-1 : ℝ) 1))
    refine Integrable.of_bound hsm_u.aestronglyMeasurable
      (B * ∫ p in Ioo (-1 : ℝ) 1, (1 - p ^ 2) ^ (-(1 / 2 : ℝ))) (Eventually.of_forall fun u => ?_)
    calc
      _ ≤ ∫ p in Ioo (-1 : ℝ) 1, ‖(1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            ∫ v, |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| *
              f (sphericalBPMap u p v) ∂σF‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in Ioo (-1 : ℝ) 1, B * (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := by
        refine integral_mono_ae (h2 u).norm (integrableOn_one_sub_sq_inv_sqrt.const_mul B) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        exact hint_bd u hp
      _ = B * ∫ p in Ioo (-1 : ℝ) 1, (1 - p ^ 2) ^ (-(1 / 2 : ℝ)) := integral_const_mul _ _
  exact ⟨h1, h2, h3⟩

/-- **Spherical Blaschke–Petkantschin Formula for Hyperplanes (`toSphere` version):**
for any continuous `g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ`,
$$\int_{(S^{m+1})^{m+2}} g(x)\,d\sigma^{\otimes (m+2)}(x)
  = \frac{1}{2} \int_{S^{m+1}} \int_{-1}^{1} (1 - p^2)^{((m+1)^2 - 2)/2}
    \int_{(S^m)^{m+2}} \bigl|\det(\mathrm{edge}(v))\bigr|
      \, g\bigl(\mathrm{sphericalBPMap}\,u\,p\,v\bigr)
    \,d\sigma_m^{\otimes (m+2)}(v)\,dp\,d\sigma(u).$$ -/
theorem integral_sphericalBlaschkePetkantschin_toSphere {m : ℕ}
    {g : (Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) → ℝ} (hg : Continuous g) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    ∫ w : Fin (m + 2) → sphere (0 : E) 1, g (fun i => (w i).1)
        ∂Measure.pi (fun _ => (volume : Measure E).toSphere) =
      (2 : ℝ)⁻¹ *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere))
          ∂volume ∂(volume : Measure E).toSphere := by
  intro E F
  let gPos : (Fin (m + 2) → E) → ℝ := fun x => max (g x) 0
  let gNeg : (Fin (m + 2) → E) → ℝ := fun x => max (-g x) 0
  have hgPos_c : Continuous gPos := hg.max continuous_const
  have hgNeg_c : Continuous gNeg := hg.neg.max continuous_const
  have hg_split : ∀ x, g x = gPos x - gNeg x := fun x => by
    dsimp only [gPos, gNeg]
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have h1 :=
    integral_sphericalBlaschkePetkantschin_toSphere_of_nonneg hgPos_c (fun _ => le_max_right _ _)
  have h2 :=
    integral_sphericalBlaschkePetkantschin_toSphere_of_nonneg hgNeg_c (fun _ => le_max_right _ _)
  let σE : Measure (Fin (m + 2) → sphere (0 : E) 1) :=
    Measure.pi fun _ => (volume : Measure E).toSphere
  let σF : Measure (Fin (m + 2) → sphere (0 : F) 1) :=
    Measure.pi fun _ => (volume : Measure F).toSphere
  let σE1 : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have : IsFiniteMeasure σE := inferInstance
  have hcont_sphere : ∀ {f : (Fin (m + 2) → E) → ℝ}, Continuous f →
      Integrable (fun w : Fin (m + 2) → sphere (0 : E) 1 => f (fun i => (w i).1)) σE := fun hf =>
    (hf.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs_sub : ∫ w, g (fun i => (w i).1) ∂σE =
      (∫ w, gPos (fun i => (w i).1) ∂σE) - (∫ w, gNeg (fun i => (w i).1) ∂σE) := by
    simp_rw [hg_split]
    exact integral_sub (hcont_sphere hgPos_c) (hcont_sphere hgNeg_c)
  obtain ⟨hPos1, hPos2, hPos3⟩ := integrable_sphericalBP_rhs hgPos_c
  obtain ⟨hNeg1, hNeg2, hNeg3⟩ := integrable_sphericalBP_rhs hgNeg_c
  have hrhs_sub :
      (∫ u : sphere (0 : E) 1,
        ∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            (∫ v : Fin (m + 2) → sphere (0 : F) 1,
              |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPMap u p v) ∂σF)
        ∂volume ∂σE1) =
      (∫ u : sphere (0 : E) 1,
        ∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            (∫ v : Fin (m + 2) → sphere (0 : F) 1,
              |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * gPos (sphericalBPMap u p v) ∂σF)
        ∂volume ∂σE1) -
      (∫ u : sphere (0 : E) 1,
        ∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            (∫ v : Fin (m + 2) → sphere (0 : F) 1,
              |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * gNeg (sphericalBPMap u p v) ∂σF)
        ∂volume ∂σE1) := by
    rw [← integral_sub hPos3 hNeg3]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← integral_sub (hPos2 u) (hNeg2 u)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← mul_sub, ← integral_sub (hPos1 u p) (hNeg1 u p)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← mul_sub, ← hg_split]
  change ∫ w, g (fun i => (w i).1) ∂σE = (2 : ℝ)⁻¹ * _
  rw [hlhs_sub, hrhs_sub, mul_sub]
  change _ = (2 : ℝ)⁻¹ * _ - (2 : ℝ)⁻¹ * _
  rw [← h1, ← h2]

private lemma measure_pi_smul_fin {α : Type*} [MeasurableSpace α] (k : ℕ) (c : ℝ≥0∞)
    (μ : Measure α) [IsFiniteMeasure μ] (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin k => c • μ) = c ^ k • Measure.pi (fun _ : Fin k => μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  have hprod : ∏ i : Fin k, (c • μ) (s i) = ∏ i : Fin k, (c * μ (s i)) :=
    Finset.prod_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Spherical Blaschke–Petkantschin Formula for Hyperplanes (`sphereProb` version):**
for any continuous `g : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) → ℝ`,
$$\mathbb E_{w \sim \sigma^{\otimes (m+2)}}\bigl[g(w)\bigr]
  = \frac{\sigma_m(S^m)^{m+2}}{2\,\sigma_{m+1}(S^{m+1})^{m+1}}
    \int_{S^{m+1}} \int_{-1}^{1} (1 - p^2)^{((m+1)^2 - 2)/2}
      \mathbb E_{v \sim \sigma_m^{\otimes (m+2)}}
        \Bigl[\bigl|\det(\mathrm{edge}(v))\bigr|\,
          g\bigl(\mathrm{sphericalBPPoint}\,u\,p\,v\bigr)\Bigr]
    \,dp\,d\sigma(u),$$
where `\sigma = sphereProb volume` on `S^{m+1}` and `\sigma_m = sphereProb volume` on `S^m`. -/
theorem integral_sphericalBlaschkePetkantschin_sphereProb {m : ℕ}
    {g : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) → ℝ}
    (hg : Continuous g) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let F := EuclideanSpace ℝ (Fin (m + 1))
    ∫ w : Fin (m + 2) → sphere (0 : E) 1, g w
        ∂Measure.pi (fun _ => sphereProb (volume : Measure E)) =
      (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2) /
          (2 * ((volume : Measure E).toSphere.real Set.univ) ^ (m + 1))) *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPPoint u p v)
              ∂Measure.pi (fun _ => sphereProb (volume : Measure F)))
          ∂volume ∂sphereProb (volume : Measure E) := by
  intro E F
  let e0 : sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let projS : E → sphere (0 : E) 1 := fun z =>
    if h : 0 < ‖z‖ then
      ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
          inv_mul_cancel₀ h.ne']⟩
    else e0
  have hprojS_cont : ∀ z : E, 0 < ‖z‖ → ContinuousAt projS z := fun z hz => by
    have hopen : {y : E | 0 < ‖y‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    have hcont_val : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) z :=
      (continuous_norm.continuousAt.inv₀ hz.ne').smul continuousAt_id
    have heq : (fun y : E => (projS y : E)) =ᶠ[𝓝 z] (fun y : E => ‖y‖⁻¹ • y) := by
      filter_upwards [hopen] with y hy
      simp [projS, norm_pos_iff.mp hy]
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hcont_val.congr heq.symm)
  let χ : (Fin (m + 2) → E) → ℝ := fun x =>
    ∏ i : Fin (m + 2), max (0 : ℝ) (min (1 : ℝ) (2 * ‖x i‖ - 1))
  let gExt : (Fin (m + 2) → E) → ℝ := fun x => χ x * g (fun i => projS (x i))
  have hχ_cont : Continuous χ :=
    continuous_finsetProd Finset.univ fun i _ =>
      continuous_const.max (continuous_const.min
        ((continuous_const.mul (continuous_norm.comp (continuous_apply i))).sub continuous_const))
  have hgExt_cont : Continuous gExt := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∀ i : Fin (m + 2), (1 / 4 : ℝ) < ‖x i‖
    · have hproj_x : ContinuousAt (fun y : Fin (m + 2) → E => fun i => projS (y i)) x :=
        continuousAt_pi.mpr fun i =>
          ContinuousAt.comp (g := projS) (f := fun y : Fin (m + 2) → E => y i)
            (hprojS_cont (x i) (by linarith [hx i])) (continuous_apply i).continuousAt
      exact hχ_cont.continuousAt.mul (hg.continuousAt.comp hproj_x)
    · push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hV : {y : Fin (m + 2) → E | ‖y i₀‖ < 1 / 2} ∈ 𝓝 x :=
        (isOpen_lt (continuous_norm.comp (continuous_apply i₀)) continuous_const).mem_nhds
          (show ‖x i₀‖ < 1 / 2 by linarith)
      have hzero : gExt =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hV] with y hy
        have hfac : max (0 : ℝ) (min (1 : ℝ) (2 * ‖y i₀‖ - 1)) = 0 := by
          have h1 : 2 * ‖y i₀‖ - 1 < 0 := by linarith
          rw [min_eq_right (by linarith), max_eq_left h1.le]
        have hχ0 : χ y = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hfac
        simp [gExt, hχ0]
      exact continuousAt_const.congr hzero.symm
  have hgExt_sphere : ∀ w : Fin (m + 2) → sphere (0 : E) 1, gExt (fun i => (w i).1) = g w := by
    intro w
    have hχ1 : χ (fun i => (w i).1) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [mem_sphere_zero_iff_norm.mp (w i).2]; norm_num
    have hproj1 : (fun i : Fin (m + 2) => projS (w i).1) = w := by
      ext i
      have h1 : ‖(w i).1‖ = 1 := mem_sphere_zero_iff_norm.mp (w i).2
      have hpos : 0 < ‖(w i).1‖ := by linarith
      have hval : (projS (w i).1 : E) = (w i).1 := by
        simp [projS, norm_pos_iff.mp hpos, h1]
      exact congrArg (fun z : E => z.ofLp _) hval
    simp [gExt, hχ1, hproj1]
  have hmain := integral_sphericalBlaschkePetkantschin_toSphere hgExt_cont
  have hσE_pos : 0 < (volume : Measure E).toSphere.real Set.univ := by
    rw [Measure.toSphere_real_apply_univ]
    have hball : 0 < (volume : Measure E).real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hdim : 0 < (Module.finrank ℝ E : ℝ) := by
      dsimp only [E]; rw [finrank_euclideanSpace_fin]; positivity
    exact mul_pos hdim hball
  have hσF_pos : 0 < (volume : Measure F).toSphere.real Set.univ := by
    rw [Measure.toSphere_real_apply_univ]
    have hball : 0 < (volume : Measure F).real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have hdim : 0 < (Module.finrank ℝ F : ℝ) := by
      dsimp only [F]; rw [finrank_euclideanSpace_fin]; positivity
    exact mul_pos hdim hball
  have hσE_ne0 : (volume : Measure E).toSphere Set.univ ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hσE_pos; exact lt_irrefl 0 hσE_pos
  have hσF_ne0 : (volume : Measure F).toSphere Set.univ ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hσF_pos; exact lt_irrefl 0 hσF_pos
  have hσE_inv_ne : ((volume : Measure E).toSphere Set.univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hσE_ne0
  have hσF_inv_ne : ((volume : Measure F).toSphere Set.univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hσF_ne0
  have htoReal_E : (((volume : Measure E).toSphere Set.univ)⁻¹).toReal =
      ((volume : Measure E).toSphere.real Set.univ)⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.real]
  have htoReal_F : (((volume : Measure F).toSphere Set.univ)⁻¹).toReal =
      ((volume : Measure F).toSphere.real Set.univ)⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.real]
  have hlhs_norm :
      ∫ w : Fin (m + 2) → sphere (0 : E) 1, g w
          ∂Measure.pi (fun _ => sphereProb (volume : Measure E)) =
        (((volume : Measure E).toSphere.real Set.univ) ^ (m + 2))⁻¹ *
          ∫ w : Fin (m + 2) → sphere (0 : E) 1, gExt (fun i => (w i).1)
            ∂Measure.pi (fun _ => (volume : Measure E).toSphere) := by
    simp_rw [← hgExt_sphere, sphereProb]
    rw [measure_pi_smul_fin (m + 2) _ ((volume : Measure E).toSphere) hσE_inv_ne,
      integral_smul_measure, ENNReal.toReal_pow, htoReal_E, inv_pow, smul_eq_mul]
  have hrhs_norm :
      ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPPoint u p v)
              ∂Measure.pi (fun _ => sphereProb (volume : Measure F)))
          ∂volume ∂sphereProb (volume : Measure E) =
        (((volume : Measure E).toSphere.real Set.univ)⁻¹ *
          (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2))⁻¹) *
        ∫ u : sphere (0 : E) 1,
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * gExt (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere))
          ∂volume ∂(volume : Measure E).toSphere := by
    have hinner_eq : ∀ (u : sphere (0 : E) 1) (p : ℝ), p ∈ Ioo (-1 : ℝ) 1 →
        (∫ v : Fin (m + 2) → sphere (0 : F) 1,
          |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPPoint u p v)
          ∂Measure.pi (fun _ => sphereProb (volume : Measure F))) =
        (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2))⁻¹ *
          ∫ v : Fin (m + 2) → sphere (0 : F) 1,
            |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * gExt (sphericalBPMap u p v)
            ∂Measure.pi (fun _ => (volume : Measure F).toSphere) := fun u p hp => by
      have hpt : ∀ v : Fin (m + 2) → sphere (0 : F) 1,
          g (sphericalBPPoint u p v) = gExt (sphericalBPMap u p v) := fun v => by
        rw [← hgExt_sphere (sphericalBPPoint u p v)]
        congr 1; ext i
        exact congrArg (fun z : E => z.ofLp _) (sphericalBPPoint_coe_eq u ⟨hp.1.le, hp.2.le⟩ v i)
      simp_rw [hpt, sphereProb]
      rw [measure_pi_smul_fin (m + 2) _ ((volume : Measure F).toSphere) hσF_inv_ne,
        integral_smul_measure, ENNReal.toReal_pow, htoReal_F, inv_pow, smul_eq_mul]
    have hp_eq : ∀ u : sphere (0 : E) 1,
        (∫ p in Ioo (-1 : ℝ) 1,
          (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
            (∫ v : Fin (m + 2) → sphere (0 : F) 1,
              |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * g (sphericalBPPoint u p v)
            ∂Measure.pi (fun _ => sphereProb (volume : Measure F)))) =
        (((volume : Measure F).toSphere.real Set.univ) ^ (m + 2))⁻¹ *
          ∫ p in Ioo (-1 : ℝ) 1,
            (1 - p ^ 2) ^ (((m + 1 : ℝ) ^ 2 - 2) / 2) *
              (∫ v : Fin (m + 2) → sphere (0 : F) 1,
                |(simplexEdgeMatrix (fun i => (v i).1.ofLp)).det| * gExt (sphericalBPMap u p v)
              ∂Measure.pi (fun _ => (volume : Measure F).toSphere)) := fun u => by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      rw [hinner_eq u p hp]; ring
    simp_rw [hp_eq]
    rw [sphereProb, integral_smul_measure, htoReal_E, smul_eq_mul, integral_const_mul, mul_assoc]
  rw [hlhs_norm, hrhs_norm, hmain]
  have hE_ne : (volume : Measure E).toSphere.real Set.univ ≠ 0 := hσE_pos.ne'
  have hF_ne : (volume : Measure F).toSphere.real Set.univ ≠ 0 := hσF_pos.ne'
  field_simp [hE_ne, hF_ne]
  ring

end

end ConvexGeom
