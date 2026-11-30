/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Affine.MahlerVolume
public import ConvexGeom.BanachSpace.BanachMazur

/-!
# Bounds on Mahler volume from Banach–Mazur distance

A bound on one volume product in terms of another and their multiplicative distortion.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace ConvexGeom

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mahler Volume Comparison via Banach–Mazur Distance:**
for any additive Haar measure `μ` and any sets `K, L` with nonempty distortion set,
$$\mathcal{P}_\mu(L) \le d_{\mathrm{BM}}(K, L)^d\,\mathcal{P}_\mu(K).$$ -/
theorem mahlerVolume_le_banachMazurDist_pow_mul [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K L : Set E} (hne : (banachMazurSet K L).Nonempty) :
    mahlerVolume μ L ≤
      ENNReal.ofReal (banachMazurDist K L ^ Module.finrank ℝ E) * mahlerVolume μ K := by
  set d := Module.finrank ℝ E
  have hbound : ∀ r ∈ banachMazurSet K L,
      mahlerVolume μ L ≤ ENNReal.ofReal (r ^ d) * mahlerVolume μ K := by
    rintro r ⟨hr1, T, hKsub, hsubrK⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    rw [← mahlerVolume_linearEquiv μ T L, mahlerVolume, mahlerVolume]
    have hvol1 : μ (T '' L) ≤ ENNReal.ofReal (r ^ d) * μ K := by
      calc
        μ (T '' L) ≤ μ (r • K) := measure_mono hsubrK
        _ = ENNReal.ofReal (r ^ d) * μ K := Measure.addHaar_smul_of_nonneg μ hr_pos.le K
    have hvol2 : μ (polarBody (T '' L)) ≤ μ (polarBody K) :=
      measure_mono (polarBody_antitone hKsub)
    calc
      μ (T '' L) * μ (polarBody (T '' L))
        ≤ (ENNReal.ofReal (r ^ d) * μ K) * μ (polarBody K) := mul_le_mul' hvol1 hvol2
      _ = ENNReal.ofReal (r ^ d) * (μ K * μ (polarBody K)) := by ring
  rcases eq_or_ne (mahlerVolume μ K) ⊤ with hKtop | hKfin
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (banachMazurDist K L ^ d) := by
      rw [ENNReal.ofReal_pos]
      exact pow_pos (lt_of_lt_of_le zero_lt_one (one_le_banachMazurDist hne)) d
    rw [hKtop, ENNReal.mul_top hpos.ne']
    exact le_top
  · have ⟨r₀, hr₀⟩ := hne
    have hLfin : mahlerVolume μ L ≠ ⊤ := by
      have h1 := hbound r₀ hr₀
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin) h1
    have hreal : (mahlerVolume μ L).toReal ≤
        banachMazurDist K L ^ d * (mahlerVolume μ K).toReal := by
      have hfor : ∀ ε : ℝ, 0 < ε →
          (mahlerVolume μ L).toReal ≤
            (banachMazurDist K L + ε) ^ d * (mahlerVolume μ K).toReal := by
        intro ε hε
        obtain ⟨r, hr_mem, hr_lt⟩ := Real.lt_sInf_add_pos hne hε
        have h1 := hbound r hr_mem
        have hto : (mahlerVolume μ L).toReal ≤ r ^ d * (mahlerVolume μ K).toReal := by
          have hrnn : 0 ≤ r ^ d := pow_nonneg (le_trans zero_le_one hr_mem.1) d
          have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin) h1
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrnn] at this
        have hpow : r ^ d ≤ (banachMazurDist K L + ε) ^ d :=
          pow_le_pow_left₀ (le_trans zero_le_one hr_mem.1) hr_lt.le d
        exact hto.trans (mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg)
      have htend : Filter.Tendsto
          (fun ε : ℝ => (banachMazurDist K L + ε) ^ d * (mahlerVolume μ K).toReal)
          (nhdsWithin 0 (Ioi 0))
          (nhds (banachMazurDist K L ^ d * (mahlerVolume μ K).toReal)) := by
        have hcont : Continuous (fun ε : ℝ =>
            (banachMazurDist K L + ε) ^ d * (mahlerVolume μ K).toReal) :=
          ((continuous_const.add continuous_id).pow d).mul continuous_const
        simpa [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hfor ε hε)
    rw [← ENNReal.ofReal_toReal hLfin, ← ENNReal.ofReal_toReal hKfin,
      ← ENNReal.ofReal_mul (pow_nonneg (le_trans zero_le_one (one_le_banachMazurDist hne)) d)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Specialization to the Euclidean unit ball:
$$\mathcal{P}_\mu(L) \le d_{\mathrm{BM}}(B_2^d, L)^d\,\mu(B_2^d)^2.$$ -/
theorem mahlerVolume_le_banachMazurDist_ball_pow_mul [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : Set E} (hL0 : (0 : E) ∈ interior L) (hLb : Bornology.IsBounded L) :
    mahlerVolume μ L ≤
      ENNReal.ofReal (banachMazurDist (closedBall (0 : E) 1) L ^ Module.finrank ℝ E) *
        μ (closedBall (0 : E) 1) ^ 2 := by
  have hB0 : (0 : E) ∈ interior (closedBall (0 : E) 1) :=
    mem_interior.mpr ⟨ball (0 : E) 1, ball_subset_closedBall, isOpen_ball,
      mem_ball_self zero_lt_one⟩
  have hne := banachMazurSet_nonempty hB0 isBounded_closedBall hL0 hLb
  have hball : mahlerVolume μ (closedBall (0 : E) 1) = μ (closedBall (0 : E) 1) ^ 2 := by
    rw [mahlerVolume, polarBody_closedBall one_pos, inv_one, sq]
  simpa [hball] using mahlerVolume_le_banachMazurDist_pow_mul μ hne

end

end ConvexGeom
