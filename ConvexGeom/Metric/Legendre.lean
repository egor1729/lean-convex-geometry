/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Metric.Polarity
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Legendre–Fenchel Duality, Infimal Convolution, and Functional Polarity

This file develops convex conjugation (the Legendre–Fenchel transform) on real inner product
spaces for extended-real functions `f : E → EReal`, infimal convolution, Fenchel–Moreau
biconjugation, bridges to `supportFn` and `polarBody`, and functional polarity for nonnegative
functions.

## Main definitions

* `ConvexGeom.epigraph`: the real epigraph `{(x, t) : E × ℝ | f x ≤ t}` of `f : E → EReal`.
* `ConvexGeom.IsProper`: `f : E → EReal` never takes `⊥` and is not identically `⊤`.
* `ConvexGeom.convexIndicator`: the `{0, ⊤}` convex indicator function of a set `S ⊆ E`.
* `ConvexGeom.erealExpNeg`: `e^{-x} : ℝ≥0∞` for `x : EReal` (`⊤` at `⊥`, `0` at `⊤`).
* `ConvexGeom.legendreTransform`: the Legendre–Fenchel conjugate
  `f*(y) = ⨆ x, ⟪x, y⟫ - f x`.
* `ConvexGeom.infimalConvolution`: `(f □ g)(x) = ⨅ y, f y + g (x - y)`.
* `ConvexGeom.polarFun`: functional polar `φ°(y) = ⨅ x, exp (-⟪x, y⟫) / φ x`.

## Main statements

* `ConvexGeom.lowerSemicontinuous_iff_isClosed_epigraph_real`: lower semicontinuity of
  `f : E → EReal` is equivalent to closedness of `epigraph f` in `E × ℝ`.
* `ConvexGeom.fenchel_young`: `⟪x, y⟫ ≤ f x + legendreTransform f y`.
* `ConvexGeom.lowerSemicontinuous_legendreTransform`,
  `ConvexGeom.convex_epigraph_legendreTransform`: `f*` is always lower semicontinuous and convex.
* `ConvexGeom.legendreTransform_legendreTransform_le`: `f** ≤ f` unconditionally.
* `ConvexGeom.legendreTransform_legendreTransform`: **Fenchel–Moreau Biconjugation Theorem** —
  for every proper, lower-semicontinuous convex `f : E → EReal` on a Hilbert space, `f** = f`.
* `ConvexGeom.legendreTransform_infimalConvolution`: `(f □ g)* = f* + g*`.
* `ConvexGeom.legendreTransform_convexIndicator_eq_supportFn`,
  `ConvexGeom.legendreTransform_supportFn_eq_convexIndicator`,
  `ConvexGeom.legendreTransform_half_norm_sq`,
  `ConvexGeom.legendreTransform_half_gauge_sq`: bridges to `supportFn`, `polarBody`, and the
  self-dual Gaussian potential `‖x‖² / 2`.
* `ConvexGeom.polarFun_exp_neg`: polarity of `e^{-f}` is `e^{-f*}`.

## References

* [R. T. Rockafellar, *Convex Analysis*][rockafellar1970], §§12–16.
* [S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis,
  Part I*][agm2015], Chapters 1–2.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

namespace ConvexGeom

public section

/-! ### 1. Epigraphs, Properness, and Lower Semicontinuity -/

section Epigraph

variable {E : Type*}

/-- The real epigraph `{(x, t) : E × ℝ | f x ≤ t}` of an extended-real function `f : E → EReal`. -/
@[expose]
def epigraph (f : E → EReal) : Set (E × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}

@[simp]
lemma mem_epigraph {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- An extended-real function `f : E → EReal` is *proper* if it never attains `⊥` and is finite at
some point (equivalently, not identically `⊤`). -/
@[expose]
def IsProper (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)

lemma IsProper.epigraph_nonempty {f : E → EReal} (hf : IsProper f) :
    (epigraph f).Nonempty := by
  obtain ⟨x, hx⟩ := hf.2
  refine ⟨(x, (f x).toReal), ?_⟩
  rw [mem_epigraph, EReal.coe_toReal hx (hf.1 x)]

/-- The convex indicator function of a set `S ⊆ E`: `0` on `S` and `⊤` outside `S`. -/
@[expose]
noncomputable def convexIndicator (S : Set E) (x : E) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

@[simp]
lemma convexIndicator_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    convexIndicator S x = 0 := by
  classical simp [convexIndicator, hx]

@[simp]
lemma convexIndicator_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    convexIndicator S x = ⊤ := by
  classical simp [convexIndicator, hx]

lemma isProper_convexIndicator {S : Set E} (hS : S.Nonempty) :
    IsProper (convexIndicator S) := by
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x ∈ S <;> simp [hx]
  · obtain ⟨x, hx⟩ := hS
    exact ⟨x, by simp [hx]⟩

lemma convex_epigraph_convexIndicator [AddCommMonoid E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) : Convex ℝ (epigraph (convexIndicator S)) := by
  have heq : epigraph (convexIndicator S) = S ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp only [mem_epigraph, mem_prod, mem_Ici]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [heq]
  exact hS.prod (convex_Ici 0)

/-- The extended-real exponential `e^{-x} ∈ ℝ≥0∞`: `⊤` at `⊥`, `0` at `⊤`, and
`ENNReal.ofReal (Real.exp (-r))` at `(r : EReal)`. -/
@[expose]
noncomputable def erealExpNeg (x : EReal) : ℝ≥0∞ :=
  if x = ⊥ then ⊤ else if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))

@[simp]
lemma erealExpNeg_bot : erealExpNeg ⊥ = ⊤ := by simp [erealExpNeg]

@[simp]
lemma erealExpNeg_top : erealExpNeg ⊤ = 0 := by simp [erealExpNeg]

@[simp]
lemma erealExpNeg_coe (r : ℝ) : erealExpNeg (r : EReal) = ENNReal.ofReal (Real.exp (-r)) := by
  simp [erealExpNeg]

lemma lowerSemicontinuous_iff_isClosed_epigraph_real [TopologicalSpace E] {f : E → EReal} :
    LowerSemicontinuous f ↔ IsClosed (epigraph f) := by
  constructor
  · intro hf
    have hcl : IsClosed {p : E × EReal | f p.1 ≤ p.2} := hf.isClosed_epigraph
    have hpre : epigraph f = (Prod.map id ((↑) : ℝ → EReal)) ⁻¹' {p : E × EReal | f p.1 ≤ p.2} :=
      rfl
    rw [hpre]
    exact hcl.preimage (continuous_id.prodMap continuous_coe_real_ereal)
  · intro hcl x a ha
    have hex : ∃ r : ℝ, a ≤ (r : EReal) ∧ (r : EReal) < f x := by
      cases a with
      | bot =>
        cases hfx : f x with
        | bot => simp [hfx] at ha
        | coe r₁ => exact ⟨r₁ - 1, bot_le, by exact_mod_cast sub_one_lt r₁⟩
        | top => exact ⟨0, bot_le, EReal.coe_lt_top 0⟩
      | coe r₀ =>
        cases hfx : f x with
        | bot => simp [hfx] at ha
        | coe r₁ =>
          have hlt : r₀ < r₁ := EReal.coe_lt_coe_iff.mp (hfx ▸ ha)
          exact ⟨(r₀ + r₁) / 2, by exact_mod_cast (by linarith : r₀ ≤ (r₀ + r₁) / 2),
            by exact_mod_cast (by linarith : (r₀ + r₁) / 2 < r₁)⟩
        | top => exact ⟨r₀ + 1, by exact_mod_cast (by linarith : r₀ ≤ r₀ + 1), EReal.coe_lt_top _⟩
      | top => exact absurd ha not_top_lt
    obtain ⟨r, har, hrf⟩ := hex
    have hmem : (x, r) ∈ (epigraph f)ᶜ := by
      simp only [mem_compl_iff, mem_epigraph, not_le]
      exact hrf
    have hnhds : (epigraph f)ᶜ ∈ 𝓝 (x, r) := hcl.isOpen_compl.mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
    filter_upwards [hU] with y hy
    have hyr : (y, r) ∉ epigraph f := hUV (mk_mem_prod hy (mem_of_mem_nhds hV))
    simp only [mem_epigraph, not_le] at hyr
    exact har.trans_lt hyr

lemma convex_epigraph_of_convexOn [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) : Convex ℝ (epigraph (fun x => (f x : EReal))) := by
  have heq : epigraph (fun x => (f x : EReal)) = {p : E × ℝ | p.1 ∈ univ ∧ f p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    simp [epigraph]
  rw [heq]
  exact hf.convex_epigraph

end Epigraph

/-! ### 2. The Legendre–Fenchel Transform -/

section LegendreTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Legendre–Fenchel transform** (convex conjugate) of `f : E → EReal`:
$$f^*(y) = \sup_{x \in E} \bigl(\langle x, y \rangle - f(x)\bigr).$$ -/
@[expose]
noncomputable def legendreTransform (f : E → EReal) (y : E) : EReal :=
  ⨆ x : E, ((⟪x, y⟫ : ℝ) : EReal) - f x

lemma sub_le_legendreTransform (f : E → EReal) (x y : E) :
    ((⟪x, y⟫ : ℝ) : EReal) - f x ≤ legendreTransform f y :=
  le_iSup (fun z : E => ((⟪z, y⟫ : ℝ) : EReal) - f z) x

lemma legendreTransform_le_iff {f : E → EReal} {y : E} {c : EReal} :
    legendreTransform f y ≤ c ↔ ∀ x : E, ((⟪x, y⟫ : ℝ) : EReal) - f x ≤ c :=
  iSup_le_iff

/-- If `f` is finite at some point, then `f*` never attains `⊥`. -/
lemma legendreTransform_ne_bot_of_exists_ne_top {f : E → EReal} (hf : ∃ x, f x ≠ ⊤) (y : E) :
    legendreTransform f y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf
  intro hbot
  have hle := sub_le_legendreTransform f x y
  rw [hbot, le_bot_iff] at hle
  cases hfx : f x with
  | top => exact hx hfx
  | bot => rw [hfx, EReal.coe_sub_bot] at hle; exact top_ne_bot hle
  | coe r => rw [hfx, ← EReal.coe_sub] at hle; exact EReal.coe_ne_bot _ hle

/-- **Fenchel–Young inequality:** `⟪x, y⟫ ≤ f x + f* y` for all `x, y ∈ E` whenever `f` is proper
(avoiding the indeterminate `⊤ + ⊥`). -/
theorem fenchel_young {f : E → EReal} (hf : IsProper f) (x y : E) :
    ((⟪x, y⟫ : ℝ) : EReal) ≤ f x + legendreTransform f y := by
  cases hfx : f x with
  | bot => exact absurd hfx (hf.1 x)
  | top =>
    rw [EReal.top_add_of_ne_bot (legendreTransform_ne_bot_of_exists_ne_top hf.2 y)]
    exact le_top
  | coe r =>
    have h := sub_le_legendreTransform f x y
    rw [hfx] at h
    rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r))).mp h

/-- Clean finite-value form of **Fenchel–Young**: if `f x ≤ r` and `f* y ≤ s`, then
`⟪x, y⟫ ≤ r + s`. -/
theorem inner_le_add_legendreTransform {f : E → EReal} {x y : E} {r s : ℝ}
    (hx : f x ≤ (r : EReal)) (hy : legendreTransform f y ≤ (s : EReal)) :
    ⟪x, y⟫ ≤ r + s := by
  have h1 : ((⟪x, y⟫ : ℝ) : EReal) - (r : EReal) ≤ ((⟪x, y⟫ : ℝ) : EReal) - f x := by
    cases hfx : f x with
    | bot => simp
    | top => rw [hfx] at hx; exact absurd hx (not_le_of_gt (EReal.coe_lt_top r))
    | coe a =>
      have har : a ≤ r := EReal.coe_le_coe_iff.mp (hfx ▸ hx)
      exact_mod_cast sub_le_sub_left har ⟪x, y⟫
  have h2 : ((⟪x, y⟫ : ℝ) : EReal) - (r : EReal) ≤ (s : EReal) :=
    h1.trans ((sub_le_legendreTransform f x y).trans hy)
  have h3 : (((⟪x, y⟫ - r : ℝ) : EReal)) ≤ (s : EReal) := by
    simpa [EReal.coe_sub] using h2
  linarith [EReal.coe_le_coe_iff.mp h3]

/-- Order reversal: if `f ≤ g` pointwise, then `g* ≤ f*`. -/
theorem legendreTransform_antitone : Antitone (legendreTransform (E := E)) := by
  intro f g hfg y
  refine iSup_le fun x => (le_iSup (fun z : E => ((⟪z, y⟫ : ℝ) : EReal) - f z) x).trans' ?_
  have h := hfg x
  cases hfx : f x with
  | bot => simp
  | top =>
    rw [hfx, top_le_iff] at h
    simp [h]
  | coe a =>
    cases hgx : g x with
    | bot => rw [hfx, hgx] at h; exact absurd h (not_le_of_gt (EReal.bot_lt_coe a))
    | top => simp [EReal.sub_top]
    | coe b =>
      have hab : a ≤ b := EReal.coe_le_coe_iff.mp (hfx ▸ hgx ▸ h)
      exact_mod_cast sub_le_sub_left hab ⟪x, y⟫

/-- **Lower semicontinuity** of the Legendre–Fenchel conjugate (unconditionally). -/
theorem lowerSemicontinuous_legendreTransform (f : E → EReal) :
    LowerSemicontinuous (legendreTransform f) := by
  refine lowerSemicontinuous_iSup fun x => ?_
  cases hfx : f x with
  | top =>
    have heq : (fun y : E => ((⟪x, y⟫ : ℝ) : EReal) - ⊤) = fun _ => ⊥ := by
      ext y; exact EReal.sub_top _
    rw [heq]
    exact lowerSemicontinuous_const
  | bot =>
    have heq : (fun y : E => ((⟪x, y⟫ : ℝ) : EReal) - ⊥) = fun _ => ⊤ := by
      ext y; exact EReal.coe_sub_bot _
    rw [heq]
    exact lowerSemicontinuous_const
  | coe r =>
    have hcont : Continuous (fun y : E => ((⟪x, y⟫ : ℝ) : EReal) - (r : EReal)) := by
      have heq : (fun y : E => ((⟪x, y⟫ : ℝ) : EReal) - (r : EReal)) =
          fun y => (((⟪x, y⟫ - r : ℝ) : EReal)) := by
        ext y; exact (EReal.coe_sub _ _).symm
      rw [heq]
      exact continuous_coe_real_ereal.comp
        ((continuous_const.inner continuous_id).sub continuous_const)
    exact hcont.lowerSemicontinuous

/-- **Convexity** of the epigraph of `f*` (unconditionally). -/
theorem convex_epigraph_legendreTransform (f : E → EReal) :
    Convex ℝ (epigraph (legendreTransform f)) := by
  rintro ⟨y₁, t₁⟩ hy₁ ⟨y₂, t₂⟩ hy₂ a b ha hb hab
  simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hy₁ hy₂ ⊢
  refine legendreTransform_le_iff.mpr fun x => ?_
  have h1 := (sub_le_legendreTransform f x y₁).trans hy₁
  have h2 := (sub_le_legendreTransform f x y₂).trans hy₂
  cases hfx : f x with
  | top => simp [EReal.sub_top]
  | bot =>
    rw [hfx, EReal.coe_sub_bot] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top t₁))
  | coe r =>
    rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_right, inner_smul_right, inner_smul_right]
    have hmul1 : a * (⟪x, y₁⟫ - r) ≤ a * t₁ := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 : b * (⟪x, y₂⟫ - r) ≤ b * t₂ := mul_le_mul_of_nonneg_left h2 hb
    have hsum : (a + b) * r = r := by rw [hab, one_mul]
    linarith

/-- **Biconjugate inequality:** `f** ≤ f` holds unconditionally for every `f : E → EReal`. -/
theorem legendreTransform_legendreTransform_le (f : E → EReal) (x : E) :
    legendreTransform (legendreTransform f) x ≤ f x := by
  refine legendreTransform_le_iff.mpr fun y => ?_
  have hxy := sub_le_legendreTransform f x y
  rw [real_inner_comm]
  cases hfx : f x with
  | top => exact le_top
  | bot =>
    rw [hfx, EReal.coe_sub_bot, top_le_iff] at hxy
    rw [hxy, EReal.sub_top]
  | coe r =>
    rw [hfx] at hxy
    cases hfy : legendreTransform f y with
    | top => simp [EReal.sub_top]
    | bot =>
      rw [hfy, ← EReal.coe_sub] at hxy
      exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe _))
    | coe s =>
      rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hxy
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- **Fenchel–Moreau Biconjugation Theorem:**
for every proper, lower-semicontinuous, convex function `f : E → EReal` on a real Hilbert space
`E`, its double Legendre–Fenchel transform recovers `f`: `f** = f`. -/
theorem legendreTransform_legendreTransform [CompleteSpace E] {f : E → EReal}
    (hf_prop : IsProper f) (hf_conv : Convex ℝ (epigraph f))
    (hf_lsc : LowerSemicontinuous f) (x₀ : E) :
    legendreTransform (legendreTransform f) x₀ = f x₀ := by
  refine le_antisymm (legendreTransform_legendreTransform_le f x₀) ?_
  suffices hcut : ∀ a : ℝ, (a : EReal) < f x₀ →
      (a : EReal) ≤ legendreTransform (legendreTransform f) x₀ by
    cases hfx : f x₀ with
    | bot => exact bot_le
    | top =>
      refine eq_top_iff.mp (le_antisymm le_top ?_)
      by_contra hlt
      push Not at hlt
      cases hbb : legendreTransform (legendreTransform f) x₀ with
      | top => exact (lt_irrefl (⊤ : EReal)) (hbb ▸ hlt)
      | bot =>
        have := hcut 0 (hfx ▸ EReal.coe_lt_top 0)
        rw [hbb] at this
        exact absurd this (not_le_of_gt (EReal.bot_lt_coe 0))
      | coe r =>
        have := hcut (r + 1) (hfx ▸ EReal.coe_lt_top (r + 1))
        rw [hbb, EReal.coe_le_coe_iff] at this
        linarith
    | coe r =>
      by_contra hlt
      push Not at hlt
      have hex : ∃ a : ℝ, legendreTransform (legendreTransform f) x₀ < (a : EReal) ∧ a < r := by
        cases hbb : legendreTransform (legendreTransform f) x₀ with
        | top => exact absurd (hbb ▸ hlt) not_top_lt
        | bot => exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
        | coe s =>
          have hsr : s < r := EReal.coe_lt_coe_iff.mp (hbb ▸ hlt)
          exact ⟨(s + r) / 2, by exact_mod_cast (by linarith : s < (s + r) / 2), by linarith⟩
      obtain ⟨a, hlt_a, har⟩ := hex
      exact (not_le_of_gt hlt_a) (hcut a (hfx ▸ EReal.coe_lt_coe_iff.mpr har))
  -- Strict Hahn–Banach separation of `(x, a) ∉ epigraph f` from the closed convex epigraph.
  have hsep : ∀ (x : E) (a : ℝ), (a : EReal) < f x →
      ∃ (u : E) (β b : ℝ), 0 ≤ β ∧ ⟪x, u⟫ + β * a < b ∧
        ∀ z : E, ∀ t : ℝ, f z ≤ (t : EReal) → b < ⟪z, u⟫ + β * t := by
    intro x a hax
    have hcl : IsClosed (epigraph f) := lowerSemicontinuous_iff_isClosed_epigraph_real.mp hf_lsc
    have hnot : (x, a) ∉ epigraph f := by simp [mem_epigraph, hax]
    obtain ⟨L, b, hLb1, hLb2⟩ := geometric_hahn_banach_point_closed hf_conv hcl hnot
    let u : E := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E ℝ))
    let β : ℝ := L (0, 1)
    have hL : ∀ (z : E) (t : ℝ), L (z, t) = ⟪z, u⟫ + β * t := fun z t => by
      have hdecomp : (z, t) = ContinuousLinearMap.inl ℝ E ℝ z + t • (0, (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm t β]
      have hu : L (ContinuousLinearMap.inl ℝ E ℝ z) = ⟪z, u⟫ := by
        change (L.comp (.inl ℝ E ℝ)) z = ⟪z, u⟫
        rw [real_inner_comm]
        exact (InnerProductSpace.toDual_symm_apply (y := L.comp (.inl ℝ E ℝ)) (x := z)).symm
      rw [hu]
    have hβ_nonneg : 0 ≤ β := by
      obtain ⟨x₁, hx₁⟩ := hf_prop.2
      let r₁ : ℝ := (f x₁).toReal
      have hfx₁ : f x₁ = (r₁ : EReal) := (EReal.coe_toReal hx₁ (hf_prop.1 x₁)).symm
      by_contra hneg
      push Not at hneg
      let s : ℝ := max 0 ((b - ⟪x₁, u⟫ - β * r₁) / β + 1)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hmem : (x₁, r₁ + s) ∈ epigraph f := by
        rw [mem_epigraph, hfx₁]
        exact_mod_cast le_add_of_nonneg_right hs0
      have hgt := hLb2 (x₁, r₁ + s) hmem
      rw [hL] at hgt
      have hs_ge : (b - ⟪x₁, u⟫ - β * r₁) / β + 1 ≤ s := le_max_right _ _
      have hmul : β * s ≤ b - ⟪x₁, u⟫ - β * r₁ + β := by
        have := mul_le_mul_of_nonpos_left hs_ge hneg.le
        rwa [mul_add, mul_one, mul_div_cancel₀ _ hneg.ne] at this
      linarith
    exact ⟨u, β, b, hβ_nonneg, hL x a ▸ hLb1, fun z t hzt => hL z t ▸ hLb2 (z, t) hzt⟩
  intro a ha
  obtain ⟨u, β, b, hβ, hlt_x₀, hgt_epi⟩ := hsep x₀ a ha
  rcases hβ.eq_or_lt with hβ0 | hβpos
  · -- Vertical separating hyperplane (`β = 0`): tilt an existing affine minorant along `-u`.
    subst hβ0
    simp only [zero_mul, add_zero] at hlt_x₀ hgt_epi
    obtain ⟨x₁, hx₁⟩ := hf_prop.2
    let r₁ : ℝ := (f x₁).toReal
    have hfx₁ : f x₁ = (r₁ : EReal) := (EReal.coe_toReal hx₁ (hf_prop.1 x₁)).symm
    obtain ⟨u₁, β₁, b₁, _, hlt_x₁, hgt_epi₁⟩ :=
      hsep x₁ (r₁ - 1) (hfx₁ ▸ EReal.coe_lt_coe_iff.mpr (sub_one_lt r₁))
    have hβ₁_pos : 0 < β₁ := by
      have h1 := hgt_epi₁ x₁ r₁ (le_of_eq hfx₁)
      linarith
    let y₁ : E := (-β₁⁻¹) • u₁
    have hfy₁_le : legendreTransform f y₁ ≤ ((-b₁ / β₁ : ℝ) : EReal) := by
      refine legendreTransform_le_iff.mpr fun z => ?_
      cases hfz : f z with
      | top => simp [EReal.sub_top]
      | bot => exact absurd hfz (hf_prop.1 z)
      | coe rz =>
        have hgt := hgt_epi₁ z rz (le_of_eq hfz)
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hinner : ⟪z, y₁⟫ = -(⟪z, u₁⟫ / β₁) := by
          simp only [y₁, inner_smul_right, neg_mul, div_eq_inv_mul]
        rw [hinner, neg_div]
        have hdiv : b₁ / β₁ < ⟪z, u₁⟫ / β₁ + rz := by
          rw [div_lt_iff₀ hβ₁_pos, add_mul, div_mul_cancel₀ _ hβ₁_pos.ne']
          linarith
        linarith
    have hgap : 0 < b - ⟪x₀, u⟫ := sub_pos.mpr hlt_x₀
    let t : ℝ := max 0 ((a - ⟪x₀, y₁⟫ - b₁ / β₁) / (b - ⟪x₀, u⟫))
    have ht0 : 0 ≤ t := le_max_left _ _
    let y : E := y₁ + (-t) • u
    have hfy_le : legendreTransform f y ≤ ((-b₁ / β₁ - t * b : ℝ) : EReal) := by
      refine legendreTransform_le_iff.mpr fun z => ?_
      cases hfz : f z with
      | top => simp [EReal.sub_top]
      | bot => exact absurd hfz (hf_prop.1 z)
      | coe rz =>
        have h1 := inner_le_add_legendreTransform (le_of_eq hfz) hfy₁_le
        have h2 := hgt_epi z rz (le_of_eq hfz)
        have hzy : ⟪z, y⟫ = ⟪z, y₁⟫ - t * ⟪z, u⟫ := by
          simp only [y, inner_add_right, inner_smul_right]; ring
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hzy]
        have h3 : t * b ≤ t * ⟪z, u⟫ := mul_le_mul_of_nonneg_left h2.le ht0
        linarith
    have hgoal : (a : EReal) ≤ ((⟪y, x₀⟫ : ℝ) : EReal) - legendreTransform f y := by
      have hsub_le : ((⟪y, x₀⟫ : ℝ) : EReal) - ((-b₁ / β₁ - t * b : ℝ) : EReal) ≤
          ((⟪y, x₀⟫ : ℝ) : EReal) - legendreTransform f y := by
        cases hfy : legendreTransform f y with
        | bot => simp
        | top =>
          rw [hfy] at hfy_le
          exact absurd hfy_le (not_le_of_gt (EReal.coe_lt_top _))
        | coe s =>
          have hs : s ≤ -b₁ / β₁ - t * b := EReal.coe_le_coe_iff.mp (hfy ▸ hfy_le)
          exact_mod_cast sub_le_sub_left hs ⟪y, x₀⟫
      refine le_trans ?_ hsub_le
      have hx₀y : ⟪y, x₀⟫ = ⟪x₀, y₁⟫ - t * ⟪x₀, u⟫ := by
        rw [real_inner_comm]
        simp only [y, inner_add_right, inner_smul_right]; ring
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hx₀y, neg_div]
      have ht_ge : (a - ⟪x₀, y₁⟫ - b₁ / β₁) / (b - ⟪x₀, u⟫) ≤ t := le_max_right _ _
      have hmul : a - ⟪x₀, y₁⟫ - b₁ / β₁ ≤ t * (b - ⟪x₀, u⟫) :=
        (div_le_iff₀ hgap).mp ht_ge
      linarith
    exact hgoal.trans (sub_le_legendreTransform (legendreTransform f) y x₀)
  · -- Non-vertical separating hyperplane (`β > 0`): directly gives dual point `y = -β⁻¹ • u`.
    let y : E := (-β⁻¹) • u
    have hfy_le : legendreTransform f y ≤ ((⟪x₀, y⟫ - a : ℝ) : EReal) := by
      refine legendreTransform_le_iff.mpr fun z => ?_
      cases hfz : f z with
      | top => simp [EReal.sub_top]
      | bot => exact absurd hfz (hf_prop.1 z)
      | coe rz =>
        have hgt := hgt_epi z rz (le_of_eq hfz)
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hz : ⟪z, y⟫ = -(⟪z, u⟫ / β) := by
          simp only [y, inner_smul_right, neg_mul, div_eq_inv_mul]
        have hx₀ : ⟪x₀, y⟫ = -(⟪x₀, u⟫ / β) := by
          simp only [y, inner_smul_right, neg_mul, div_eq_inv_mul]
        rw [hz, hx₀]
        have hlt' : ⟪x₀, u⟫ / β + a < ⟪z, u⟫ / β + rz := by
          have : (⟪x₀, u⟫ + β * a) / β < (⟪z, u⟫ + β * rz) / β :=
            div_lt_div_of_pos_right (hlt_x₀.trans hgt) hβpos
          rwa [add_div, add_div, mul_div_cancel_left₀ _ hβpos.ne',
            mul_div_cancel_left₀ _ hβpos.ne'] at this
        linarith
    have hgoal : (a : EReal) ≤ ((⟪y, x₀⟫ : ℝ) : EReal) - legendreTransform f y := by
      cases hfy : legendreTransform f y with
      | bot => simp
      | top =>
        rw [hfy] at hfy_le
        exact absurd hfy_le (not_le_of_gt (EReal.coe_lt_top _))
      | coe s =>
        have hs : s ≤ ⟪x₀, y⟫ - a := EReal.coe_le_coe_iff.mp (hfy ▸ hfy_le)
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm]
        linarith
    exact hgoal.trans (sub_le_legendreTransform (legendreTransform f) y x₀)

/-! ### 3. Algebraic, Affine, and Infimal Convolution Rules -/

/-- Shifting the value of `f` by a constant `c : ℝ` shifts `f*` by `-c`. -/
theorem legendreTransform_add_const (f : E → EReal) (c : ℝ) (y : E) :
    legendreTransform (fun x => f x + (c : EReal)) y = legendreTransform f y - (c : EReal) := by
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    have h := sub_le_legendreTransform f x y
    cases hfx : f x with
    | top => simp [EReal.sub_top]
    | bot =>
      rw [hfx, EReal.coe_sub_bot, top_le_iff] at h
      simp [h]
    | coe r =>
      rw [hfx] at h
      cases hfy : legendreTransform f y with
      | top => simp
      | bot =>
        rw [hfy, ← EReal.coe_sub] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      | coe s =>
        rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  · rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
    refine legendreTransform_le_iff.mpr fun x => ?_
    have h := sub_le_legendreTransform (fun z => f z + (c : EReal)) x y
    cases hfx : f x with
    | top => simp [EReal.sub_top]
    | bot =>
      rw [hfx, EReal.bot_add, EReal.coe_sub_bot, top_le_iff] at h
      simp [h]
    | coe r =>
      rw [hfx] at h
      cases hfy : legendreTransform (fun z => f z + (c : EReal)) y with
      | top => simp
      | bot =>
        rw [hfy, ← EReal.coe_add, ← EReal.coe_sub] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      | coe s =>
        rw [hfy, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

/-- Translating the domain of `f` adds a linear term to `f*`:
`(x ↦ f (x - a))*(y) = f*(y) + ⟪a, y⟫`. -/
theorem legendreTransform_comp_sub (f : E → EReal) (a y : E) :
    legendreTransform (fun x => f (x - a)) y =
      legendreTransform f y + ((⟪a, y⟫ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    have h := sub_le_legendreTransform f (x - a) y
    cases hfx : f (x - a) with
    | top => simp [EReal.sub_top]
    | bot =>
      rw [hfx, EReal.coe_sub_bot, top_le_iff] at h
      simp [h]
    | coe r =>
      rw [hfx] at h
      cases hfy : legendreTransform f y with
      | top => simp
      | bot =>
        rw [hfy, ← EReal.coe_sub] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      | coe s =>
        rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left] at h
        rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
  · rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    refine legendreTransform_le_iff.mpr fun z => ?_
    have h := sub_le_legendreTransform (fun x => f (x - a)) (z + a) y
    simp only [add_sub_cancel_right] at h
    cases hfz : f z with
    | top => simp [EReal.sub_top]
    | bot =>
      rw [hfz, EReal.coe_sub_bot, top_le_iff] at h
      simp [h]
    | coe r =>
      rw [hfz] at h
      cases hfy : legendreTransform (fun x => f (x - a)) y with
      | top => simp
      | bot =>
        rw [hfy, ← EReal.coe_sub] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      | coe s =>
        rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_left] at h
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith

/-- Linear-equivalence covariance of the Legendre–Fenchel transform (functional analogue of
`polarBody_linearEquiv_image`): `(f ∘ T)* y = f* ((T⁻¹)† y)`. -/
theorem legendreTransform_comp_linearEquiv [FiniteDimensional ℝ E] (f : E → EReal)
    (T : E ≃ₗ[ℝ] E) (y : E) :
    legendreTransform (fun x => f (T x)) y =
      legendreTransform f (adjointLinearEquiv T.symm y) := by
  unfold legendreTransform
  rw [← T.symm.toEquiv.iSup_comp]
  refine iSup_congr fun z => ?_
  have hinner : ⟪T.symm z, y⟫ = ⟪z, adjointLinearEquiv T.symm y⟫ := by
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right]
    rfl
  simp [hinner]

/-- **Infimal convolution** of two extended-real functions:
`(f □ g)(x) = ⨅ y, (f y + g (x - y))`. -/
@[expose]
noncomputable def infimalConvolution (f g : E → EReal) (x : E) : EReal :=
  ⨅ y : E, f y + g (x - y)

/-- **Conjugate of infimal convolution:**
for functions `f, g : E → EReal` never taking `⊥`, `(f □ g)* = f* + g*`. -/
theorem legendreTransform_infimalConvolution {f g : E → EReal}
    (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) (y : E) :
    legendreTransform (infimalConvolution f g) y =
      legendreTransform f y + legendreTransform g y := by
  by_cases hft : ∀ x, f x = ⊤
  · have hfg : ∀ x, infimalConvolution f g x = ⊤ := fun x => by
      simp [infimalConvolution, hft, EReal.top_add_of_ne_bot (hg _)]
    have hfstar : legendreTransform f y = ⊥ := by
      simp [legendreTransform, hft, EReal.sub_top]
    have hfgstar : legendreTransform (infimalConvolution f g) y = ⊥ := by
      simp [legendreTransform, hfg, EReal.sub_top]
    rw [hfgstar, hfstar, EReal.bot_add]
  by_cases hgt : ∀ x, g x = ⊤
  · have hfg : ∀ x, infimalConvolution f g x = ⊤ := fun x => by
      simp [infimalConvolution, hgt, EReal.add_top_of_ne_bot (hf _)]
    have hgstar : legendreTransform g y = ⊥ := by
      simp [legendreTransform, hgt, EReal.sub_top]
    have hfgstar : legendreTransform (infimalConvolution f g) y = ⊥ := by
      simp [legendreTransform, hfg, EReal.sub_top]
    rw [hfgstar, hgstar, EReal.add_bot]
  push Not at hft hgt
  have hfstar_ne_bot : legendreTransform f y ≠ ⊥ := legendreTransform_ne_bot_of_exists_ne_top hft y
  have hgstar_ne_bot : legendreTransform g y ≠ ⊥ := legendreTransform_ne_bot_of_exists_ne_top hgt y
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    cases hfs : legendreTransform f y with
    | bot => exact absurd hfs hfstar_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hgstar_ne_bot]; exact le_top
    | coe sf =>
      cases hgs : legendreTransform g y with
      | bot => exact absurd hgs hgstar_ne_bot
      | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot sf)]; exact le_top
      | coe sg =>
        have hinf : (((⟪x, y⟫ - (sf + sg) : ℝ) : EReal)) ≤ infimalConvolution f g x := by
          refine le_iInf fun u => ?_
          cases hfu : f u with
          | bot => exact absurd hfu (hf u)
          | top => rw [EReal.top_add_of_ne_bot (hg _)]; exact le_top
          | coe rf =>
            cases hgu : g (x - u) with
            | bot => exact absurd hgu (hg _)
            | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf)]; exact le_top
            | coe rg =>
              have h1 := inner_le_add_legendreTransform (le_of_eq hfu) (le_of_eq hfs)
              have h2 := inner_le_add_legendreTransform (le_of_eq hgu) (le_of_eq hgs)
              rw [inner_sub_left] at h2
              rw [← EReal.coe_add, EReal.coe_le_coe_iff]
              linarith
        cases hfgx : infimalConvolution f g x with
        | top => simp [EReal.sub_top]
        | bot =>
          rw [hfgx] at hinf
          exact absurd hinf (not_le_of_gt (EReal.bot_lt_coe _))
        | coe r =>
          rw [hfgx, EReal.coe_le_coe_iff] at hinf
          rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
  · have hpair : ∀ u v : E,
        (((⟪u, y⟫ : ℝ) : EReal) - f u) + (((⟪v, y⟫ : ℝ) : EReal) - g v) ≤
          legendreTransform (infimalConvolution f g) y := fun u v => by
      cases hfu : f u with
      | top => simp [EReal.sub_top]
      | bot => exact absurd hfu (hf u)
      | coe rf =>
        cases hgv : g v with
        | top => simp [EReal.sub_top]
        | bot => exact absurd hgv (hg v)
        | coe rg =>
          have hinf : infimalConvolution f g (u + v) ≤ ((rf + rg : ℝ) : EReal) := by
            refine (iInf_le (fun w => f w + g (u + v - w)) u).trans ?_
            simp [hfu, hgv, EReal.coe_add]
          have hle := sub_le_legendreTransform (infimalConvolution f g) (u + v) y
          refine le_trans ?_ hle
          cases hfg : infimalConvolution f g (u + v) with
          | bot => simp
          | top =>
            rw [hfg] at hinf
            exact absurd hinf (not_le_of_gt (EReal.coe_lt_top _))
          | coe r =>
            have hr : r ≤ rf + rg := EReal.coe_le_coe_iff.mp (hfg ▸ hinf)
            rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
              EReal.coe_le_coe_iff, inner_add_left]
            linarith
    cases hfg : legendreTransform (infimalConvolution f g) y with
    | top => exact le_top
    | bot =>
      obtain ⟨u, hu⟩ := hft
      obtain ⟨v, hv⟩ := hgt
      have h := hpair u v
      rw [hfg, le_bot_iff] at h
      cases hfu : f u with
      | top => exact absurd hfu hu
      | bot => exact absurd hfu (hf u)
      | coe rf =>
        cases hgv : g v with
        | top => exact absurd hgv hv
        | bot => exact absurd hgv (hg v)
        | coe rg =>
          rw [hfu, hgv, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add] at h
          exact absurd h (EReal.coe_ne_bot _)
    | coe M =>
      have hfst_le : ∀ v : E,
          legendreTransform f y + (((⟪v, y⟫ : ℝ) : EReal) - g v) ≤ (M : EReal) :=
        fun v => by
          cases hgv : g v with
          | top => simp [EReal.sub_top]
          | bot => exact absurd hgv (hg v)
          | coe rg =>
            rw [← EReal.coe_sub, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
              (.inl (EReal.coe_ne_top _))]
            refine legendreTransform_le_iff.mpr fun u => ?_
            rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
            have h := hpair u v
            rw [hfg, hgv, ← EReal.coe_sub] at h
            exact h
      cases hfs : legendreTransform f y with
      | bot => exact absurd hfs hfstar_ne_bot
      | top =>
        obtain ⟨v, hv⟩ := hgt
        have h := hfst_le v
        rw [hfs] at h
        cases hgv : g v with
        | top => exact absurd hgv hv
        | bot => exact absurd hgv (hg v)
        | coe rg =>
          rw [hgv, ← EReal.coe_sub, EReal.top_add_coe] at h
          exact absurd h (not_le_of_gt (EReal.coe_lt_top M))
      | coe sf =>
        rw [add_comm, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot sf))
          (.inl (EReal.coe_ne_top sf))]
        refine legendreTransform_le_iff.mpr fun v => ?_
        rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot sf)) (.inl (EReal.coe_ne_top sf)),
          add_comm]
        simpa [hfs] using hfst_le v

/-! ### 4. Bridges to Support Functions, Polar Bodies, and Gaussian Potentials -/

/-- The Legendre–Fenchel transform of the convex indicator of a convex body `K` is its support
function: `(convexIndicator K)* y = supportFn K y`. -/
theorem legendreTransform_convexIndicator_eq_supportFn (K : ConvexBody E) (y : E) :
    legendreTransform (convexIndicator (K : Set E)) y = (supportFn K y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    by_cases hx : x ∈ (K : Set E)
    · simp only [convexIndicator_of_mem hx, sub_zero]
      exact_mod_cast inner_le_supportFn hx y
    · simp [convexIndicator_of_notMem hx, EReal.sub_top]
  · obtain ⟨x, hxK, hxeq⟩ := exists_mem_supportFn_eq K y
    have h := sub_le_legendreTransform (convexIndicator (K : Set E)) x y
    simpa [convexIndicator_of_mem hxK, hxeq] using h

/-- For a convex body `K` in a Hilbert space, the conjugate of its support function is its convex
indicator. -/
theorem legendreTransform_supportFn_eq_convexIndicator [CompleteSpace E] (K : ConvexBody E)
    (x : E) :
    legendreTransform (fun y => (supportFn K y : EReal)) x = convexIndicator (K : Set E) x := by
  have heq : (fun y => (supportFn K y : EReal)) = legendreTransform (convexIndicator (K : Set E)) :=
    funext fun y => (legendreTransform_convexIndicator_eq_supportFn K y).symm
  rw [heq]
  exact legendreTransform_legendreTransform (isProper_convexIndicator K.nonempty)
    (convex_epigraph_convexIndicator K.convex)
    (lowerSemicontinuous_iff_isClosed_epigraph_real.mpr <| by
      have hset : epigraph (convexIndicator (K : Set E)) = (K : Set E) ×ˢ Ici (0 : ℝ) := by
        ext ⟨z, t⟩
        simp only [mem_epigraph, mem_prod, mem_Ici]
        by_cases hz : z ∈ (K : Set E) <;> simp [hz]
      rw [hset]
      exact K.isClosed.prod isClosed_Ici) x

/-- **Self-duality of the Gaussian potential:** `(‖·‖² / 2)* = ‖·‖² / 2`. -/
theorem legendreTransform_half_norm_sq (y : E) :
    legendreTransform (fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  · have h := sub_le_legendreTransform (fun x : E => ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y y
    rw [real_inner_self_eq_norm_sq, ← EReal.coe_sub] at h
    simpa [show ‖y‖ ^ 2 - ‖y‖ ^ 2 / 2 = ‖y‖ ^ 2 / 2 by ring] using h

/-- **Quadratic gauge–polar duality:** for a convex body `K` with `0 ∈ interior K`,
`((gauge K)^2 / 2)* y = (supportFn K y)^2 / 2 = (gauge (polarBody K) y)^2 / 2`. -/
theorem legendreTransform_half_gauge_sq (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (y : E) :
    legendreTransform (fun x : E => ((gauge (K : Set E) x ^ 2 / 2 : ℝ) : EReal)) y =
      ((gauge (polarBody (K : Set E)) y ^ 2 / 2 : ℝ) : EReal) := by
  have hdual : gauge (polarBody (K : Set E)) y = supportFn K y :=
    gauge_polarBody_eq_supportFn K (interior_subset h0) y
  rw [hdual]
  have hsupp_nonneg : 0 ≤ supportFn K y := by
    have h0K : (0 : E) ∈ (K : Set E) := interior_subset h0
    have h := inner_le_supportFn h0K y
    simpa using h
  refine le_antisymm ?_ ?_
  · refine legendreTransform_le_iff.mpr fun x => ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hgx_nn : 0 ≤ gauge (K : Set E) x := gauge_nonneg _
    have hinner : ⟪x, y⟫ ≤ gauge (K : Set E) x * supportFn K y := by
      have hnhds : (K : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
      by_cases hgx : gauge (K : Set E) x = 0
      · have hzero : x = 0 := by
          by_contra hx0
          obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
          have hRpos : 0 < R + 1 := by
            have : (0 : ℝ) ≤ R := by
              have h0m := hR (interior_subset h0)
              simpa [Metric.mem_closedBall] using h0m
            linarith
          have hpos : 0 < ‖x‖ / (R + 1) := div_pos (norm_pos_iff.mpr hx0) hRpos
          have hle : ‖x‖ / (R + 1) ≤ gauge (K : Set E) x := by
            refine le_csInf ((absorbent_nhds_zero hnhds).gauge_set_nonempty) ?_
            rintro r ⟨hr0, hxr⟩
            have hxr' : x ∈ r • Metric.closedBall (0 : E) (R + 1) :=
              Set.smul_set_mono (hR.trans (Metric.closedBall_subset_closedBall (by linarith))) hxr
            rcases hxr' with ⟨z, hz, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            rw [norm_smul, Real.norm_of_nonneg hr0.le, div_le_iff₀ hRpos]
            nlinarith
          linarith
        simp [hzero]
      · have hgx_pos : 0 < gauge (K : Set E) x := lt_of_le_of_ne hgx_nn (Ne.symm hgx)
        have hmem : (gauge (K : Set E) x)⁻¹ • x ∈ (K : Set E) := by
          have hcl : (gauge (K : Set E) x)⁻¹ • x ∈ closure (K : Set E) := by
            refine (gauge_le_one_iff_mem_closure K.convex hnhds).mp ?_
            rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx_pos.le), smul_eq_mul,
              inv_mul_cancel₀ hgx_pos.ne']
          rwa [K.isClosed.closure_eq] at hcl
        have hs := inner_le_supportFn hmem y
        rw [inner_smul_left, RCLike.conj_to_real] at hs
        exact (inv_mul_le_iff₀ hgx_pos).mp hs
    have hsq : 0 ≤ (gauge (K : Set E) x - supportFn K y) ^ 2 := sq_nonneg _
    nlinarith
  · obtain ⟨x₀, hx₀K, hx₀eq⟩ := exists_mem_supportFn_eq K y
    let t : ℝ := supportFn K y
    have hgx₀ : gauge (K : Set E) x₀ ≤ 1 := gauge_le_one_of_mem hx₀K
    have h := sub_le_legendreTransform
      (fun x : E => ((gauge (K : Set E) x ^ 2 / 2 : ℝ) : EReal)) (t • x₀) y
    refine le_trans ?_ h
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_smul_left, RCLike.conj_to_real, hx₀eq,
      gauge_smul_of_nonneg hsupp_nonneg, smul_eq_mul]
    have hgx₀_nn : 0 ≤ gauge (K : Set E) x₀ := gauge_nonneg _
    have hsq : (t * gauge (K : Set E) x₀) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      have : gauge (K : Set E) x₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t]
    linarith

/-! ### 5. Functional Polarity for Nonnegative Functions -/

/-- The **functional polar** (log-concave duality transform) of `φ : E → ℝ≥0∞`:
$$\varphi^\circ(y) = \inf_{x \in E} \frac{e^{-\langle x, y \rangle}}{\varphi(x)},$$
so that `(e^{-f})° = e^{-f*}` and `φ x * φ° y ≤ e^{-⟪x, y⟫}`. -/
@[expose]
noncomputable def polarFun (φ : E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  ⨅ x : E, ENNReal.ofReal (Real.exp (-⟪x, y⟫)) / φ x

/-- Functional polarity inequality: `φ x * φ° y ≤ e^{-⟪x, y⟫}` whenever `φ x ≠ ⊤`. -/
theorem mul_polarFun_le {φ : E → ℝ≥0∞} {x y : E} (hfin : φ x ≠ ⊤) :
    φ x * polarFun φ y ≤ ENNReal.ofReal (Real.exp (-⟪x, y⟫)) := by
  by_cases hx0 : φ x = 0
  · simp [hx0]
  · calc
      φ x * polarFun φ y
        ≤ φ x * (ENNReal.ofReal (Real.exp (-⟪x, y⟫)) / φ x) := by
          gcongr
          exact iInf_le (fun z => ENNReal.ofReal (Real.exp (-⟪z, y⟫)) / φ z) x
      _ = ENNReal.ofReal (Real.exp (-⟪x, y⟫)) := ENNReal.mul_div_cancel hx0 hfin

/-- Exponential bridge between `polarFun` and `legendreTransform`:
for `f : E → EReal` never attaining `⊥`, `polarFun (erealExpNeg ∘ f) y = e^{-f* y}` whenever
`f* y = s` is finite. -/
theorem polarFun_exp_neg {f : E → EReal} (hf : ∀ x, f x ≠ ⊥) {y : E} {s : ℝ}
    (hs : legendreTransform f y = (s : EReal)) :
    polarFun (fun x => erealExpNeg (f x)) y = ENNReal.ofReal (Real.exp (-s)) := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    obtain ⟨t, ht1, ht2⟩ := exists_between hgt
    have ht_pos : 0 < t := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans ht1
    have ht_ne_top : t ≠ ⊤ := ne_top_of_lt ht2
    let s' : ℝ := -Real.log t.toReal
    have hs'_lt : s' < s := by
      have ht_gt : Real.exp (-s) < t.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le ht_ne_top).mp ht1
      have hlog := Real.log_lt_log (Real.exp_pos _) ht_gt
      rw [Real.log_exp] at hlog
      dsimp only [s']; linarith
    have hlt_sup : (s' : EReal) < legendreTransform f y := by
      rw [hs]; exact_mod_cast hs'_lt
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hlt_sup
    cases hfx : f x with
    | bot => exact absurd hfx (hf x)
    | top => rw [hfx, EReal.sub_top] at hx; exact absurd hx (not_lt_of_ge bot_le)
    | coe r =>
      rw [hfx, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx
      have hle := iInf_le (fun z => ENNReal.ofReal (Real.exp (-⟪z, y⟫)) / erealExpNeg (f z)) x
      rw [hfx, erealExpNeg_coe, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
        ← Real.exp_sub] at hle
      have hexp : Real.exp (-⟪x, y⟫ - -r) < t.toReal := by
        have hlt_exp : -⟪x, y⟫ - -r < -s' := by linarith
        have h1 := Real.exp_lt_exp.mpr hlt_exp
        have h2 : Real.exp (-s') = t.toReal := by
          dsimp only [s']; rw [neg_neg, Real.exp_log (ENNReal.toReal_pos ht_pos.ne' ht_ne_top)]
        rwa [h2] at h1
      have hlt_t : ENNReal.ofReal (Real.exp (-⟪x, y⟫ - -r)) < t := by
        rw [← ENNReal.ofReal_toReal ht_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ht_pos.ne' ht_ne_top)).mpr hexp
      exact not_lt_of_ge hle (hlt_t.trans ht2)
  · refine le_iInf fun x => ?_
    dsimp only
    cases hfx : f x with
    | bot => exact absurd hfx (hf x)
    | top =>
      rw [erealExpNeg_top, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      exact le_top
    | coe r =>
      rw [erealExpNeg_coe, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      have h1 := inner_le_add_legendreTransform (le_of_eq hfx) (le_of_eq hs)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end LegendreTransform

end

end ConvexGeom
