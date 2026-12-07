/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.Combinatorial
public import ConvexGeom.Polytope.Faces
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Half-Ball Separation, Minkowski–Weyl `H → V` Duality, and Polytope Facet Geometry

This module provides foundational polyhedral and convex-geometric building blocks:

1. **Origin-interiority / half-ball separation:** if a convex set `K ⊆ E` does not contain `0` in
   its interior, then `volume (closedBall 0 R \ K) ≥ ½ volume (closedBall 0 R)`.
2. **Minkowski–Weyl `H → V` duality:** every bounded finite intersection of closed half-spaces
   `hPolyhedron H` has finitely many extreme points and equals their convex hull.
3. **Arbitrary-dimensional polytope facet geometry:** canonical vertices `polytopeVertices V`,
   codimension-1 exposed facets `polytopeFacets V`, proper-face facet separation, and vertex
   pulling cone covers (`pulling_cover`, `pulling_cone_inter`).

## Main definitions

* `ConvexGeom.hPolyhedron`: finite half-space intersection `{x | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}`.
* `ConvexGeom.tightHalfspaces`: active constraints `{h ∈ H | ⟪x, h.1⟫ = h.2}` at `x`.
* `ConvexGeom.polytopeVertices`: the extreme points of `convexHull ℝ (V : Set E)`.
* `ConvexGeom.polytopeFacets`: the vertex sets of all facets of `convexHull ℝ (V : Set E)`.

## Main statements

* `ConvexGeom.volume_closedBall_sdiff_ge_half_of_zero_notMem_interior`,
  `ConvexGeom.volume_real_closedBall_sdiff_ge_half_of_zero_notMem_interior`: half-ball lower bound
  when `0 ∉ interior K`.
* `ConvexGeom.finite_extremePoints_hPolyhedron`,
  `ConvexGeom.hPolyhedron_eq_convexHull_extremePoints`: Minkowski–Weyl `H → V` theorem.
* `ConvexGeom.polytopeFacets_spec`, `ConvexGeom.exists_facet_superset_notMem`,
  `ConvexGeom.pulling_cover`, `ConvexGeom.pulling_cone_inter`: facet structure and pulling cones.

## References

* [G. M. Ziegler, *Lectures on Polytopes*][ziegler1995], Lectures 1–2.
* [J. A. De Loera, J. Rambau, and F. Santos, *Triangulations*][deloera2010], §4.3.2.
-/

open MeasureTheory Set Finset Metric
open scoped RealInnerProductSpace ENNReal Pointwise

namespace ConvexGeom

public section

/-! ### 1. Origin-Interiority / Half-Ball Separation -/

section HalfBallSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Half-Ball Separation (`ℝ≥0∞` form):**
if `K : Set E` is convex and `0 ∉ interior K`, then for any `R`, at least half of the volume
of `closedBall 0 R` lies outside `K`:
$$\mathrm{vol}(B_R) \le 2\,\mathrm{vol}(B_R \setminus K).$$ -/
theorem volume_closedBall_sdiff_ge_half_of_zero_notMem_interior
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∉ interior K) {R : ℝ} :
    volume (closedBall (0 : E) R) ≤ 2 * volume (closedBall (0 : E) R \ K) := by
  by_cases hne : (interior K).Nonempty
  · obtain ⟨f, hfu⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior h0
    simp only [map_zero] at hfu
    have hf_ge : ∀ y ∈ K, 0 ≤ f y := by
      have hcl : closure (interior K) ⊆ {y : E | 0 ≤ f y} :=
        closure_minimal (fun y hy => (hfu y hy).le)
          (isClosed_le continuous_const f.continuous)
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hne] at hcl
      exact fun y hy => hcl (subset_closure hy)
    let Hneg : Set E := closedBall (0 : E) R ∩ {x : E | f x < 0}
    let Hpos : Set E := closedBall (0 : E) R ∩ {x : E | 0 < f x}
    let Hzero : Set E := closedBall (0 : E) R ∩ {x : E | f x = 0}
    have hHneg_sub : Hneg ⊆ closedBall (0 : E) R \ K := fun x ⟨hxB, hfx⟩ =>
      ⟨hxB, fun hxK => not_lt_of_ge (hf_ge x hxK) hfx⟩
    have hker_ne : LinearMap.ker f.toLinearMap ≠ ⊤ := by
      intro htop
      obtain ⟨y, hy⟩ := hne
      have hmem : y ∈ LinearMap.ker f.toLinearMap := htop ▸ Submodule.mem_top
      have : f y = 0 := hmem
      linarith [hfu y hy]
    have hHzero : volume Hzero = 0 :=
      measure_mono_null inter_subset_right (Measure.addHaar_submodule volume _ hker_ne)
    have hHpos_eq : volume Hpos = volume Hneg := by
      have hpre : (-1 : ℝ) • Hneg = Hpos := by
        ext x
        simp only [Hneg, Hpos, mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
          inv_neg, inv_one, neg_smul, one_smul, mem_inter_iff, mem_closedBall_zero_iff,
          norm_neg, Set.mem_ofPred_eq, map_neg, neg_lt_zero]
      rw [← hpre, Measure.addHaar_smul]
      simp
    have hcov : closedBall (0 : E) R ⊆ Hneg ∪ (Hpos ∪ Hzero) := by
      intro x hx
      rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr (Or.inr ⟨hx, heq⟩)
      · exact Or.inr (Or.inl ⟨hx, hgt⟩)
    calc
      volume (closedBall (0 : E) R)
        ≤ volume (Hneg ∪ (Hpos ∪ Hzero)) := measure_mono hcov
      _ ≤ volume Hneg + (volume Hpos + volume Hzero) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = 2 * volume Hneg := by rw [hHpos_eq, hHzero, add_zero, two_mul]
      _ ≤ 2 * volume (closedBall (0 : E) R \ K) := mul_le_mul_right (measure_mono hHneg_sub) 2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hvolK : volume K = 0 := by
      rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact measure_empty
      · have hne_top : affineSpan ℝ K ≠ ⊤ := by
          intro htop
          obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty hK).mpr ⟨x₀, hx₀⟩
          rcases mem_intrinsicInterior.mp hx with ⟨y, hy, _⟩
          rcases mem_interior.mp hy with ⟨U, hUK, hUopen, hyU⟩
          rcases isOpen_induced_iff.mp hUopen with ⟨V, hVopen, rfl⟩
          have hVK : V ⊆ K := fun z hz =>
            hUK (show (⟨z, htop ▸ trivial⟩ : affineSpan ℝ K) ∈ (↑) ⁻¹' V from hz)
          have hy_int : (y : E) ∈ interior K := mem_interior.mpr ⟨V, hVK, hVopen, hyU⟩
          rw [hne] at hy_int
          exact hy_int
        have hv_ne : vectorSpan ℝ K ≠ ⊤ := by
          intro hvtop
          apply hne_top
          rw [eq_top_iff]
          intro y _
          have hy : y -ᵥ x₀ ∈ vectorSpan ℝ K := hvtop ▸ Submodule.mem_top
          rw [← direction_affineSpan] at hy
          simpa using AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ K hx₀)
        have hKsub : K ⊆ (fun v : E => x₀ + v) '' (vectorSpan ℝ K : Set E) := fun y hy =>
          ⟨y - x₀, vsub_mem_vectorSpan ℝ hy hx₀, add_sub_cancel x₀ y⟩
        have hvol_shift : volume ((fun v : E => x₀ + v) '' (vectorSpan ℝ K : Set E)) = 0 := by
          have hpre : (fun v : E => x₀ + v) '' (vectorSpan ℝ K : Set E) =
              (fun y : E => -x₀ + y) ⁻¹' (vectorSpan ℝ K : Set E) := by
            ext y; constructor
            · rintro ⟨v, hv, rfl⟩; simpa using hv
            · intro hy; exact ⟨-x₀ + y, hy, by simp⟩
          rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume _ hv_ne]
        exact measure_mono_null hKsub hvol_shift
    rw [measure_sdiff_null hvolK]
    exact le_mul_of_one_le_left (by simp) (by norm_num)

/-- **Half-Ball Separation (`ℝ` form):**
if `K : Set E` is convex and `0 ∉ interior K`, then
$$\frac{1}{2}\,\mathrm{vol}(B_R) \le \mathrm{vol}(B_R \setminus K).$$ -/
theorem volume_real_closedBall_sdiff_ge_half_of_zero_notMem_interior
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∉ interior K) {R : ℝ} :
    volume.real (closedBall (0 : E) R) / 2 ≤ volume.real (closedBall (0 : E) R \ K) := by
  have h := volume_closedBall_sdiff_ge_half_of_zero_notMem_interior hK h0 (R := R)
  have hfin : volume (closedBall (0 : E) R \ K) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E) R).measure_lt_top.ne
      (measure_mono Set.sdiff_subset)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change volume.real (closedBall (0 : E) R) ≤ 2 * volume.real (closedBall (0 : E) R \ K) at hreal
  linarith

end HalfBallSeparation

/-! ### 2. Minkowski–Weyl `H → V` Duality -/

section HPolyhedron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed convex polyhedron cut out by a finite set of half-spaces `(a, b) ∈ H`:
`{x | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}`. -/
@[expose]
def hPolyhedron (H : Finset (E × ℝ)) : Set E :=
  {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}

omit [FiniteDimensional ℝ E] in
lemma mem_hPolyhedron {H : Finset (E × ℝ)} {x : E} :
    x ∈ hPolyhedron H ↔ ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2 := Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma convex_hPolyhedron (H : Finset (E × ℝ)) : Convex ℝ (hPolyhedron H) := by
  intro x hx y hy a b ha hb hab h hh
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  calc
    a * ⟪x, h.1⟫ + b * ⟪y, h.1⟫ ≤ a * h.2 + b * h.2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx h hh) ha)
        (mul_le_mul_of_nonneg_left (hy h hh) hb)
    _ = h.2 := by rw [← add_mul, hab, one_mul]

omit [FiniteDimensional ℝ E] in
lemma isClosed_hPolyhedron (H : Finset (E × ℝ)) : IsClosed (hPolyhedron H) := by
  have heq : hPolyhedron H = ⋂ h ∈ (H : Set (E × ℝ)), {x : E | ⟪x, h.1⟫ ≤ h.2} := by
    ext x; simp [hPolyhedron]
  rw [heq]
  exact isClosed_biInter fun h _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma isCompact_hPolyhedron_of_isBounded {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded (hPolyhedron H)) : IsCompact (hPolyhedron H) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hPolyhedron H) hb

/-- The subset of half-space constraints in `H` that hold with equality at `x`. -/
@[expose]
noncomputable def tightHalfspaces (H : Finset (E × ℝ)) (x : E) : Finset (E × ℝ) := by
  classical exact H.filter fun h => ⟪x, h.1⟫ = h.2

omit [FiniteDimensional ℝ E] in
lemma mem_tightHalfspaces {H : Finset (E × ℝ)} {x : E} {h : E × ℝ} :
    h ∈ tightHalfspaces H x ↔ h ∈ H ∧ ⟪x, h.1⟫ = h.2 := by
  classical simp [tightHalfspaces]

/-- Every extreme point `x` of `hPolyhedron H` has tight constraint normals spanning `E`. -/
theorem span_tightHalfspaces_eq_top_of_mem_extremePoints
    {H : Finset (E × ℝ)} {x : E} (hx : x ∈ (hPolyhedron H).extremePoints ℝ) :
    Submodule.span ℝ (Prod.fst '' (tightHalfspaces H x : Set (E × ℝ))) = ⊤ := by
  classical
  by_contra hne_top
  have horth_ne : (Submodule.span ℝ (Prod.fst '' (tightHalfspaces H x : Set (E × ℝ))))ᗮ ≠ ⊥ := by
    intro hbot
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Prod.fst '' (tightHalfspaces H x : Set (E × ℝ))))
    rw [hbot, finrank_bot, add_zero] at hadd
    exact hne_top (Submodule.eq_top_of_finrank_eq hadd)
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hv_tight : ∀ h ∈ tightHalfspaces H x, ⟪v, h.1⟫ = 0 := fun h hh => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ v).mp hv_orth h.1 (Submodule.subset_span ⟨h, hh, rfl⟩)
  let H_strict : Finset (E × ℝ) := H.filter fun h => ⟪x, h.1⟫ < h.2
  have hmargin : ∃ m : ℝ, 0 < m ∧ ∀ h ∈ H_strict, m ≤ h.2 - ⟪x, h.1⟫ := by
    by_cases hne : H_strict.Nonempty
    · refine ⟨H_strict.inf' hne fun h => h.2 - ⟪x, h.1⟫, ?_, fun h hh => Finset.inf'_le _ hh⟩
      rw [Finset.lt_inf'_iff]
      intro h hh
      linarith [(Finset.mem_filter.mp hh).2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun h hh => by simp [hne] at hh⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hmargin
  have hnorm_bound : ∃ M : ℝ, 0 < M ∧ ∀ h ∈ H, ‖h.1‖ ≤ M := by
    by_cases hH : H.Nonempty
    · refine ⟨(H.sup' hH fun h => ‖h.1‖) + 1, ?_, fun h hh => ?_⟩
      · obtain ⟨h₀, hh₀⟩ := hH
        linarith [(norm_nonneg h₀.1).trans (Finset.le_sup' (f := fun h : E × ℝ => ‖h.1‖) hh₀)]
      · exact (Finset.le_sup' (f := fun h : E × ℝ => ‖h.1‖) hh).trans (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hH
      exact ⟨1, zero_lt_one, fun h hh => by simp [hH] at hh⟩
  obtain ⟨M, hM_pos, hM_le⟩ := hnorm_bound
  set ε : ℝ := m / (M * ‖v‖)
  have hε_pos : 0 < ε := div_pos hm_pos (mul_pos hM_pos (norm_pos_iff.mpr hv_ne))
  have hpm : ∀ σ : ℝ, |σ| = 1 → x + (σ * ε) • v ∈ hPolyhedron H := by
    intro σ hσ h hh
    have hle : ⟪x, h.1⟫ ≤ h.2 := hx.1 h hh
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    by_cases htight : ⟪x, h.1⟫ = h.2
    · rw [htight, hv_tight h (mem_tightHalfspaces.mpr ⟨hh, htight⟩), mul_zero, add_zero]
    · have hst : h ∈ H_strict := Finset.mem_filter.mpr ⟨hh, lt_of_le_of_ne hle htight⟩
      have h1 : σ * ε * ⟪v, h.1⟫ ≤ ε * (‖v‖ * ‖h.1‖) := by
        calc
          σ * ε * ⟪v, h.1⟫ ≤ |σ * ε * ⟪v, h.1⟫| := le_abs_self _
          _ = |σ| * |ε| * |⟪v, h.1⟫| := by rw [abs_mul, abs_mul]
          _ = ε * |⟪v, h.1⟫| := by rw [hσ, one_mul, abs_of_pos hε_pos]
          _ ≤ ε * (‖v‖ * ‖h.1‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v h.1) hε_pos.le
      have h2 : ε * (‖v‖ * ‖h.1‖) ≤ m := by
        calc
          ε * (‖v‖ * ‖h.1‖) ≤ ε * (‖v‖ * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM_le h hh) (norm_nonneg v))
              hε_pos.le
          _ = m := by dsimp only [ε]; rw [mul_comm ‖v‖ M]; exact div_mul_cancel₀ m (by positivity)
      linarith [hm_le h hst]
  have hmid : x ∈ openSegment ℝ (x + (1 * ε) • v) (x + (-1 * ε) • v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : x + (1 * ε) • v = x := hx.2 (hpm 1 (by simp)) (hpm (-1) (by simp)) hmid
  have hzero : (1 * ε) • v = 0 := by simpa using heq
  rcases smul_eq_zero.mp hzero with hε0 | hv0
  · linarith
  · exact hv_ne hv0

/-- Every finite half-space intersection has only finitely many extreme points. -/
theorem finite_extremePoints_hPolyhedron (H : Finset (E × ℝ)) :
    ((hPolyhedron H).extremePoints ℝ).Finite := by
  classical
  have hinj : Set.InjOn (tightHalfspaces H) ((hPolyhedron H).extremePoints ℝ) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have horth :
        x₁ - x₂ ∈ (Submodule.span ℝ (Prod.fst '' (tightHalfspaces H x₁ : Set (E × ℝ))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hy
      rintro _ ⟨h, hh, rfl⟩
      rw [real_inner_comm, inner_sub_left, (mem_tightHalfspaces.mp hh).2,
        (mem_tightHalfspaces.mp (hEq ▸ hh)).2, sub_self]
    rw [span_tightHalfspaces_eq_top_of_mem_extremePoints hx₁, Submodule.top_orthogonal_eq_bot,
      Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  have hsub : tightHalfspaces H '' ((hPolyhedron H).extremePoints ℝ) ⊆
      (H.powerset : Set (Finset (E × ℝ))) := by
    rintro _ ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ H)
  exact Set.Finite.of_finite_image (H.powerset.finite_toSet.subset hsub) hinj

/-- **Minkowski–Weyl `H → V` Theorem:**
every bounded finite intersection of closed half-spaces `hPolyhedron H` equals the convex hull
of its finite set of extreme points. -/
theorem hPolyhedron_eq_convexHull_extremePoints {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded (hPolyhedron H)) :
    hPolyhedron H = convexHull ℝ ((finite_extremePoints_hPolyhedron H).toFinset : Set E) := by
  rw [Set.Finite.coe_toFinset]
  exact (convexHull_extremePoints_eq (isCompact_hPolyhedron_of_isBounded hb)
    (convex_hPolyhedron H)).symm

/-- Existential `H → V` wrapper: every bounded `hPolyhedron H` is `convexHull ℝ V` for a finite
set `V` equal to its extreme points. -/
theorem exists_finset_convexHull_eq_hPolyhedron {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded (hPolyhedron H)) :
    ∃ V : Finset E, hPolyhedron H = convexHull ℝ (V : Set E) ∧
      (V : Set E) = (hPolyhedron H).extremePoints ℝ :=
  ⟨(finite_extremePoints_hPolyhedron H).toFinset,
    hPolyhedron_eq_convexHull_extremePoints hb, Set.Finite.coe_toFinset _⟩

end HPolyhedron

/-! ### 3. Arbitrary-Dimensional Polytope Facets and Pulling Geometry -/

section PolytopeFaceGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma vectorSpan_convexHull_eq (s : Set E) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  apply le_antisymm
  · rw [← direction_affineSpan ℝ (convexHull ℝ s), ← direction_affineSpan ℝ s]
    exact AffineSubspace.direction_le (affineSpan_le.mpr
      (convexHull_min (subset_affineSpan ℝ s) (affineSpan ℝ s).convex))
  · exact vectorSpan_mono ℝ (subset_convexHull ℝ s)

/-- The finite set of vertices (extreme points) of `convexHull ℝ (V : Set E)`. -/
@[expose]
noncomputable def polytopeVertices (V : Finset E) : Finset E := by
  classical exact V.filter fun v => v ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ

omit [FiniteDimensional ℝ E] in
lemma polytopeVertices_subset (V : Finset E) : polytopeVertices V ⊆ V := by
  classical exact Finset.filter_subset _ V

omit [FiniteDimensional ℝ E] in
lemma polytopeVertices_coe (V : Finset E) :
    (polytopeVertices V : Set E) = (convexHull ℝ (V : Set E)).extremePoints ℝ := by
  classical
  ext x
  simp only [polytopeVertices, Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun hx => ⟨extremePoints_convexHull_subset hx, hx⟩⟩

lemma convexHull_polytopeVertices (V : Finset E) :
    convexHull ℝ (polytopeVertices V : Set E) = convexHull ℝ (V : Set E) := by
  rw [polytopeVertices_coe]
  exact convexHull_extremePoints_eq (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)

omit [FiniteDimensional ℝ E] in
lemma polytopeVertices_congr {V₁ V₂ : Finset E}
    (h : convexHull ℝ (V₁ : Set E) = convexHull ℝ (V₂ : Set E)) :
    polytopeVertices V₁ = polytopeVertices V₂ := by
  apply Finset.coe_injective
  rw [polytopeVertices_coe, polytopeVertices_coe, h]

lemma polytopeVertices_idem (V : Finset E) :
    polytopeVertices (polytopeVertices V) = polytopeVertices V :=
  polytopeVertices_congr (convexHull_polytopeVertices V)

lemma polytopeVertices_nonempty_iff {V : Finset E} :
    (polytopeVertices V).Nonempty ↔ V.Nonempty := by
  constructor
  · exact fun ⟨x, hx⟩ => ⟨x, polytopeVertices_subset V hx⟩
  · intro hV
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hch := convexHull_polytopeVertices V
    rw [hemp, Finset.coe_empty, convexHull_empty] at hch
    obtain ⟨x, hx⟩ := hV
    exact Set.notMem_empty x (hch ▸ subset_convexHull ℝ (V : Set E) hx)

lemma vectorSpan_polytopeVertices (V : Finset E) :
    vectorSpan ℝ (polytopeVertices V : Set E) = vectorSpan ℝ (V : Set E) := by
  rw [← vectorSpan_convexHull_eq (polytopeVertices V : Set E), convexHull_polytopeVertices,
    vectorSpan_convexHull_eq]

/-- Vertex average (barycenter) of a finite point set `V`. -/
private noncomputable def vertexBarycenter (V : Finset E) : E :=
  (V.card : ℝ)⁻¹ • ∑ v ∈ V, v

omit [FiniteDimensional ℝ E] in
private lemma vertexBarycenter_mem_convexHull {V : Finset E} (hV : V.Nonempty) :
    vertexBarycenter V ∈ convexHull ℝ (V : Set E) := by
  have hc : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hsum1 : ∑ _v ∈ V, (V.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  rw [Finset.convexHull_eq]
  refine ⟨fun _ => (V.card : ℝ)⁻¹, fun _ _ => inv_nonneg.mpr hc.le, hsum1, ?_⟩
  rw [V.centerMass_eq_of_sum_1 id hsum1]
  simp [vertexBarycenter, Finset.smul_sum]

omit [FiniteDimensional ℝ E] in
private lemma sub_vertexBarycenter_mem_vectorSpan {V : Finset E} {v : E} (hv : v ∈ V) :
    v - vertexBarycenter V ∈ vectorSpan ℝ (V : Set E) := by
  have hch := vertexBarycenter_mem_convexHull ⟨v, hv⟩
  rw [← vectorSpan_convexHull_eq (V : Set E)]
  exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ hv) hch

/-- Vertices of `V` shifted by `vertexBarycenter V` into `vectorSpan ℝ (V : Set E)`. -/
private noncomputable def shiftedVertices (V : Finset E) : Finset (vectorSpan ℝ (V : Set E)) := by
  classical
  exact V.attach.image fun v =>
    ⟨v.1 - vertexBarycenter V, sub_vertexBarycenter_mem_vectorSpan v.2⟩

omit [FiniteDimensional ℝ E] in
private lemma sum_shiftedVertices_eq_zero (V : Finset E) :
    ∑ w ∈ shiftedVertices V, (w : E) = 0 := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [shiftedVertices]
  · have hinj : Set.InjOn (fun v : {x // x ∈ V} =>
        (⟨v.1 - vertexBarycenter V, sub_vertexBarycenter_mem_vectorSpan v.2⟩ :
          vectorSpan ℝ (V : Set E))) (V.attach : Set {x // x ∈ V}) := fun a _ b _ h => by
      have h1 : a.1 - vertexBarycenter V = b.1 - vertexBarycenter V := congrArg Subtype.val h
      exact Subtype.ext (sub_left_injective h1)
    have hsum : ∑ w ∈ shiftedVertices V, (w : E) = ∑ v ∈ V, (v - vertexBarycenter V) := by
      dsimp only [shiftedVertices]
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      exact Finset.sum_attach V (fun v => v - vertexBarycenter V)
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hc : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_pos.ne'
    simp [vertexBarycenter, smul_smul, mul_inv_cancel₀ hc]

omit [FiniteDimensional ℝ E] in
private lemma span_shiftedVertices_eq_top {V : Finset E} :
    Submodule.span ℝ (shiftedVertices V : Set (vectorSpan ℝ (V : Set E))) = ⊤ := by
  classical
  set W := vectorSpan ℝ (V : Set E)
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have hmem_span : x ∈ Submodule.span ℝ
      ((W.subtype : W → E) '' (shiftedVertices V : Set W)) := by
    rw [vectorSpan_def] at hx
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c a _ ha => Submodule.smul_mem _ c ha) hx
    rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv₁' : v₁ - vertexBarycenter V ∈
        (W.subtype : W → E) '' (shiftedVertices V : Set W) :=
      ⟨⟨v₁ - vertexBarycenter V, sub_vertexBarycenter_mem_vectorSpan hv₁⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v₁, hv₁⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    have hv₂' : v₂ - vertexBarycenter V ∈
        (W.subtype : W → E) '' (shiftedVertices V : Set W) :=
      ⟨⟨v₂ - vertexBarycenter V, sub_vertexBarycenter_mem_vectorSpan hv₂⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v₂, hv₂⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
    have heq : v₁ -ᵥ v₂ = (v₁ - vertexBarycenter V) - (v₂ - vertexBarycenter V) := by
      rw [vsub_eq_sub]; abel
    dsimp only
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.subset_span hv₁') (Submodule.subset_span hv₂')
  rw [← Submodule.map_span] at hmem_span
  rcases hmem_span with ⟨y, hy, hyx⟩
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

/-- The origin lies in the relative interior of `convexHull ℝ (shiftedVertices V)` inside
`vectorSpan ℝ (V : Set E)`. -/
private lemma zero_mem_interior_shiftedVertices {V : Finset E} (hV : V.Nonempty) :
    (0 : vectorSpan ℝ (V : Set E)) ∈
      interior (convexHull ℝ (shiftedVertices V : Set (vectorSpan ℝ (V : Set E)))) := by
  classical
  set W := vectorSpan ℝ (V : Set E)
  set S : Finset W := shiftedVertices V
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hV
    exact ⟨⟨v - vertexBarycenter V, sub_vertexBarycenter_mem_vectorSpan hv⟩,
      Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hS_span : Submodule.span ℝ (S : Set W) = ⊤ := span_shiftedVertices_eq_top
  have hS_sum : ∑ w ∈ S, w = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    exact sum_shiftedVertices_eq_zero V
  obtain ⟨B, hBS, hBspan, hBind⟩ := exists_linearIndependent ℝ (S : Set W)
  rw [hS_span] at hBspan
  have hBfin : B.Finite := S.finite_toSet.subset hBS
  let Bfin : Finset W := hBfin.toFinset
  have hBfin_sub : Bfin ⊆ S := fun w hw => Finset.mem_coe.mp (hBS (hBfin.mem_toFinset.mp hw))
  let b : Module.Basis Bfin ℝ W :=
    Module.Basis.mk (v := fun i : Bfin => (i : W))
      (hBind.comp (fun i : Bfin => (⟨i.1, hBfin.mem_toFinset.mp i.2⟩ : B))
        (fun a b h => Subtype.ext (congrArg (fun x : B => (x : W)) h)))
      (by
        rw [← hBspan]
        refine Submodule.span_mono fun w hw => ⟨⟨w, hBfin.mem_toFinset.mpr hw⟩, rfl⟩)
  have hb_apply : ∀ i : Bfin, b i = (i : W) := fun i => by simp [b]
  have hN_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  set α : W → ℝ := fun y => (S.card : ℝ)⁻¹ * ∑ i : Bfin, b.repr y i
  set coeff : W → W → ℝ := fun y w =>
    (S.card : ℝ)⁻¹ + (if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0) - α y
  have hcoeff_cont : ∀ w ∈ S, Continuous (fun y : W => coeff y w) := fun w _ => by
    have hrepr : ∀ i : Bfin, Continuous (fun y : W => b.repr y i) := fun i =>
      (b.coord i).continuous_of_finiteDimensional
    have hα : Continuous α := by
      dsimp only [α]
      exact continuous_const.mul (by fun_prop)
    dsimp only [coeff]
    split_ifs with hw
    · exact (continuous_const.add (hrepr ⟨w, hw⟩)).sub hα
    · exact (continuous_const.add continuous_const).sub hα
  have hcoeff_zero : ∀ w ∈ S, coeff 0 w = (S.card : ℝ)⁻¹ := fun w _ => by simp [coeff, α]
  have hopen : IsOpen {y : W | ∀ w ∈ S, 0 < coeff y w} := by
    have heq : {y : W | ∀ w ∈ S, 0 < coeff y w} = ⋂ w ∈ (S : Set W), {y : W | 0 < coeff y w} := by
      ext y; simp
    rw [heq]
    exact isOpen_biInter_finset fun w hw => isOpen_lt continuous_const (hcoeff_cont w hw)
  have h0_mem : (0 : W) ∈ {y : W | ∀ w ∈ S, 0 < coeff y w} := fun w hw => by
    rw [hcoeff_zero w hw]; exact inv_pos.mpr hN_pos
  have hsub : {y : W | ∀ w ∈ S, 0 < coeff y w} ⊆ convexHull ℝ (S : Set W) := by
    intro y hy
    rw [Finset.convexHull_eq]
    have hsum1 : ∑ w ∈ S, coeff y w = 1 := by
      have hBsum : ∑ w ∈ S, (if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0) =
          ∑ i : Bfin, b.repr y i := by
        rw [← Finset.sum_subset hBfin_sub (fun w _ hw => by simp [hw])]
        rw [Finset.univ_eq_attach, ← Finset.sum_attach Bfin
          (fun w => if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0)]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      simp only [coeff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, hBsum, α]
      rw [mul_inv_cancel₀ hN_pos.ne', ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      ring
    refine ⟨coeff y, fun w hw => (hy w hw).le, hsum1, ?_⟩
    rw [S.centerMass_eq_of_sum_1 id hsum1]
    have hlin : ∑ w ∈ S, coeff y w • w =
        ((S.card : ℝ)⁻¹ - α y) • (∑ w ∈ S, w) +
          ∑ w ∈ S, (if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0) • w := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [coeff]; rw [sub_smul, add_smul, sub_smul]; abel
    have hBlin : ∑ w ∈ S, (if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0) • w = y := by
      rw [← Finset.sum_subset hBfin_sub (fun w _ hw => by simp [hw])]
      rw [← Finset.sum_attach Bfin
        (fun w => (if hw : w ∈ Bfin then b.repr y ⟨w, hw⟩ else 0) • w)]
      have hsum_eq : ∑ i ∈ Bfin.attach,
            (if hw : i.1 ∈ Bfin then b.repr y ⟨i.1, hw⟩ else 0) • i.1 =
          ∑ i : Bfin, b.repr y i • b i := by
        rw [← Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2, hb_apply]
      rw [hsum_eq, b.sum_repr y]
    simp only [id_eq]
    rw [hlin, hS_sum, smul_zero, zero_add, hBlin]
  exact mem_interior.mpr ⟨_, hsub, hopen, h0_mem⟩

/-- The finite set of facet vertex sets of `convexHull ℝ (V : Set E)` when
`0 < finrank ℝ (vectorSpan ℝ (V : Set E))` (and `∅` for 0-dimensional or empty `V`). -/
noncomputable def polytopeFacets (V : Finset E) : Finset (Finset E) := by
  classical
  if 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) then
    let Vext := polytopeVertices V
    let S := shiftedVertices Vext
    let c := vertexBarycenter Vext
    exact (facetNormals S).image fun u : vectorSpan ℝ (Vext : Set E) =>
      Vext.filter fun v => ⟪v - c, (u : E)⟫ = 1
  else
    exact ∅

lemma polytopeFacets_congr {V₁ V₂ : Finset E}
    (h : convexHull ℝ (V₁ : Set E) = convexHull ℝ (V₂ : Set E)) :
    polytopeFacets V₁ = polytopeFacets V₂ := by
  classical
  have hvs : vectorSpan ℝ (V₁ : Set E) = vectorSpan ℝ (V₂ : Set E) := by
    rw [← vectorSpan_convexHull_eq, h, vectorSpan_convexHull_eq]
  unfold polytopeFacets
  rw [hvs]
  split_ifs
  · exact congrArg
      (fun Vext : Finset E =>
        let S := shiftedVertices Vext
        let c := vertexBarycenter Vext
        (facetNormals S).image fun u : vectorSpan ℝ (Vext : Set E) =>
          Vext.filter fun v => ⟪v - c, (u : E)⟫ = 1)
      (polytopeVertices_congr h)
  · rfl

omit [FiniteDimensional ℝ E] in
private lemma shifted_convexHull_iff {V : Finset E} (x : E) :
    x ∈ convexHull ℝ (V : Set E) ↔
      ∃ hx : x - vertexBarycenter V ∈ vectorSpan ℝ (V : Set E),
        (⟨x - vertexBarycenter V, hx⟩ : vectorSpan ℝ (V : Set E)) ∈
          convexHull ℝ (shiftedVertices V : Set (vectorSpan ℝ (V : Set E))) := by
  classical
  set W := vectorSpan ℝ (V : Set E)
  set c := vertexBarycenter V
  let φ : W →ᵃ[ℝ] E :=
    { toFun := fun w => c + (w : E)
      linear := W.subtype
      map_vadd' := fun p v => by change c + ((v : E) + (p : E)) = (v : E) + (c + (p : E)); abel }
  have himg : φ '' (shiftedVertices V : Set W) = (V : Set E) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨⟨v, hv⟩, _, rfl⟩
      simpa [φ, c] using hv
    · intro hy
      refine ⟨⟨y - c, sub_vertexBarycenter_mem_vectorSpan hy⟩, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
      · change c + (y - c) = y; abel
  have hch_img : φ '' convexHull ℝ (shiftedVertices V : Set W) = convexHull ℝ (V : Set E) := by
    rw [φ.image_convexHull, himg]
  constructor
  · intro hx
    rw [← hch_img] at hx
    rcases hx with ⟨w, hw, rfl⟩
    have hsub : (φ w) - c = (w : E) := by change c + (w : E) - c = (w : E); abel
    refine ⟨hsub.symm ▸ w.2, ?_⟩
    convert hw using 1
    exact Subtype.ext hsub
  · rintro ⟨hx, hmem⟩
    rw [← hch_img]
    exact ⟨⟨x - c, hx⟩, hmem, by change c + (x - c) = x; abel⟩

/-- Characterization of membership in `convexHull ℝ V` via `facetNormals (shiftedVertices Vext)`. -/
private lemma mem_convexHull_iff_facetNormals {V : Finset E} (hV : V.Nonempty) (x : E) :
    x ∈ convexHull ℝ (V : Set E) ↔
      x - vertexBarycenter (polytopeVertices V) ∈
          vectorSpan ℝ (polytopeVertices V : Set E) ∧
        ∀ u ∈ facetNormals (shiftedVertices (polytopeVertices V)),
          ⟪x - vertexBarycenter (polytopeVertices V), (u : E)⟫ ≤ 1 := by
  set Vext := polytopeVertices V
  have hVext : Vext.Nonempty := polytopeVertices_nonempty_iff.mpr hV
  have h0 := zero_mem_interior_shiftedVertices hVext
  rw [← convexHull_polytopeVertices V, shifted_convexHull_iff]
  constructor
  · rintro ⟨hx, hmem⟩
    refine ⟨hx, fun u hu => ?_⟩
    rw [weyl_minkowski_halfspaces h0] at hmem
    exact hmem u hu
  · rintro ⟨hx, hall⟩
    refine ⟨hx, ?_⟩
    rw [weyl_minkowski_halfspaces h0]
    exact hall

/-- Every `F ∈ polytopeFacets V` is the vertex set of a genuine codimension-1 exposed facet of
`convexHull ℝ V`. -/
lemma polytopeFacets_spec {V : Finset E} (hV : V.Nonempty) {F : Finset E}
    (hF : F ∈ polytopeFacets V) :
    F ⊆ polytopeVertices V ∧
    F.Nonempty ∧
    IsExtreme ℝ (convexHull ℝ (V : Set E)) (convexHull ℝ (F : Set E)) ∧
    polytopeVertices F = F ∧
    Module.finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := by
  classical
  have hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := by
    by_contra h0
    simp [polytopeFacets, h0] at hF
  set Vext := polytopeVertices V
  have hVext : Vext.Nonempty := polytopeVertices_nonempty_iff.mpr hV
  set W := vectorSpan ℝ (Vext : Set E)
  have hW_eq : W = vectorSpan ℝ (V : Set E) := vectorSpan_polytopeVertices V
  have hW_pos : 0 < Module.finrank ℝ W := hW_eq ▸ hdim
  set S : Finset W := shiftedVertices Vext
  set c : E := vertexBarycenter Vext
  simp only [polytopeFacets, hdim] at hF
  rcases Finset.mem_image.mp hF with ⟨u, hu, rfl⟩
  set Fu : Finset E := Vext.filter fun v => ⟪v - c, (u : E)⟫ = 1
  have hF_sub : Fu ⊆ Vext := Finset.filter_subset _ _
  have hle_Vext : ∀ v ∈ Vext, ⟪v - c, (u : E)⟫ ≤ 1 := fun v hv =>
    ((mem_convexHull_iff_facetNormals hV v).mp
      (subset_convexHull ℝ _ (polytopeVertices_subset V hv))).2 u hu
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (u : E)).toLinearMap
  have hf_apply : ∀ z : E, f z = ⟪z, (u : E)⟫ := fun z => by
    simpa [f] using real_inner_comm z (u : E)
  have hle_f : ∀ v ∈ (Vext : Set E), f v ≤ 1 + ⟪c, (u : E)⟫ := fun v hv => by
    have h1 := hle_Vext v hv
    rw [inner_sub_left] at h1
    rw [hf_apply]
    linarith
  have hF_inter : convexHull ℝ (V : Set E) ∩ {x : E | f x = 1 + ⟪c, (u : E)⟫} =
      convexHull ℝ (Fu : Set E) := by
    rw [← convexHull_polytopeVertices V, convexHull_inter_hyperplane _ f (1 + ⟪c, (u : E)⟫) hle_f]
    congr 1; ext v
    simp only [mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Fu, Finset.mem_filter, hf_apply]
    constructor
    · rintro ⟨hv, hfv⟩
      refine ⟨hv, ?_⟩
      rw [inner_sub_left]; linarith
    · rintro ⟨hv, heq⟩
      refine ⟨hv, ?_⟩
      rw [inner_sub_left] at heq; linarith
  have hF_ext : IsExtreme ℝ (convexHull ℝ (V : Set E)) (convexHull ℝ (Fu : Set E)) := by
    rw [← hF_inter]
    have hbound : convexHull ℝ (V : Set E) ⊆ {x : E | f x ≤ 1 + ⟪c, (u : E)⟫} := by
      rw [← convexHull_polytopeVertices V]
      exact convexHull_min hle_f (convex_halfSpace_le f.isLinear _)
    refine ⟨inter_subset_left, ?_⟩
    rintro x hx y hy z ⟨_, hz⟩ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨hx, (hbound hx).antisymm (le_of_not_gt fun hlt => ?_)⟩
    change f (s • x + t • y) = 1 + ⟪c, (u : E)⟫ at hz
    simp only [map_add, map_smul, smul_eq_mul] at hz
    have hlt' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hs)
      (mul_le_mul_of_nonneg_left (hbound hy) ht.le)
    rw [← add_mul, hst, one_mul, hz] at hlt'
    exact hlt'.false
  have hF_verts : polytopeVertices Fu = Fu := by
    apply Finset.coe_injective
    rw [polytopeVertices_coe]
    apply Set.Subset.antisymm extremePoints_convexHull_subset
    intro v hv
    have hv_extP : v ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
      rw [← polytopeVertices_coe]; exact hF_sub hv
    exact ⟨subset_convexHull ℝ _ hv, fun x hx y hy hseg =>
      hv_extP.2 (hF_ext.subset hx) (hF_ext.subset hy) hseg⟩
  have hu_ext : u ∈ (polarBody (S : Set W)).extremePoints ℝ := mem_facetNormals.mp hu
  have hspan_tight := span_tightVertices_eq_top_of_mem_extremePoints_polarBody hu_ext
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hemp : tightVertices S u = ∅ := by ext w; simp [mem_tightVertices, hu0]
    rw [hemp, Finset.coe_empty, Submodule.span_empty] at hspan_tight
    have : Module.finrank ℝ W = 0 := by
      rw [← finrank_top (R := ℝ) (M := W), ← hspan_tight, finrank_bot]
    omega
  have htight_ne : (tightVertices S u).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, Submodule.span_empty] at hspan_tight
    have : Module.finrank ℝ W = 0 := by
      rw [← finrank_top (R := ℝ) (M := W), ← hspan_tight, finrank_bot]
    omega
  have hF_ne : Fu.Nonempty := by
    obtain ⟨w, hw⟩ := htight_ne
    obtain ⟨hwS, hwu⟩ := mem_tightVertices.mp hw
    rcases Finset.mem_image.mp hwS with ⟨⟨v, hv⟩, _, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hwu⟩⟩
  -- Codimension 1: `vectorSpan Fu` corresponds to `(ℝ ∙ u)ᗮ` inside `W`.
  have hcodim : Module.finrank ℝ (vectorSpan ℝ (Fu : Set E)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := by
    rw [← hW_eq]
    have hsubW : vectorSpan ℝ (Fu : Set E) ≤ W := vectorSpan_mono ℝ (Finset.coe_subset.mpr hF_sub)
    let L : Submodule ℝ W := (vectorSpan ℝ (Fu : Set E)).comap W.subtype
    have hL_fin : Module.finrank ℝ L = Module.finrank ℝ (vectorSpan ℝ (Fu : Set E)) := by
      have hmap : L.map W.subtype = vectorSpan ℝ (Fu : Set E) :=
        Submodule.map_comap_eq_of_le (by simpa using hsubW)
      rw [← hmap, ← LinearMap.range_domRestrict]
      exact (LinearEquiv.ofInjective (W.subtype.domRestrict L)
        (fun a b h => Subtype.ext (Subtype.ext (by simpa using h)))).finrank_eq
    -- Upper bound: `L ≤ (ℝ ∙ u)ᗮ`, whose finrank is `finrank W - 1`.
    have hL_orth : L ≤ (ℝ ∙ u)ᗮ := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hwE : (w : E) ∈ vectorSpan ℝ (Fu : Set E) := hw
      rw [vectorSpan_def] at hwE
      change ⟪(w : E), (u : E)⟫ = 0
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha => by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hwE
      rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      have h1 : ⟪v₁ - c, (u : E)⟫ = 1 := (Finset.mem_filter.mp hv₁).2
      have h2 : ⟪v₂ - c, (u : E)⟫ = 1 := (Finset.mem_filter.mp hv₂).2
      dsimp only
      rw [vsub_eq_sub, show v₁ - v₂ = (v₁ - c) - (v₂ - c) by abel, inner_sub_left, h1, h2, sub_self]
    have horth_fin : Module.finrank ℝ (ℝ ∙ (u : W))ᗮ + 1 = Module.finrank ℝ W := by
      have h1 : Module.finrank ℝ (ℝ ∙ (u : W)) + Module.finrank ℝ (ℝ ∙ (u : W))ᗮ =
          Module.finrank ℝ W := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : W))
      have h2 : Module.finrank ℝ (ℝ ∙ (u : W)) = 1 := finrank_span_singleton hu_ne
      omega
    have hle : Module.finrank ℝ L + 1 ≤ Module.finrank ℝ W := by
      have hmono : Module.finrank ℝ L ≤ Module.finrank ℝ (ℝ ∙ (u : W))ᗮ :=
        Submodule.finrank_mono hL_orth
      omega
    -- Lower bound: `L ⊔ (ℝ ∙ w₀) = ⊤` for any `w₀ ∈ tightVertices S u`.
    obtain ⟨w₀, hw₀⟩ := htight_ne
    have hsup_top : L ⊔ (ℝ ∙ w₀) = ⊤ := by
      rw [eq_top_iff, ← hspan_tight, Submodule.span_le]
      intro w hw
      obtain ⟨hwS, hwu⟩ := mem_tightVertices.mp hw
      obtain ⟨hw₀S, hw₀u⟩ := mem_tightVertices.mp hw₀
      rcases Finset.mem_image.mp hwS with ⟨⟨v, hv⟩, _, rfl⟩
      rcases Finset.mem_image.mp hw₀S with ⟨⟨v₀, hv₀⟩, _, rfl⟩
      have hvF : v ∈ Fu := Finset.mem_filter.mpr ⟨hv, hwu⟩
      have hv₀F : v₀ ∈ Fu := Finset.mem_filter.mpr ⟨hv₀, hw₀u⟩
      have hdiff : (⟨v - c, sub_vertexBarycenter_mem_vectorSpan hv⟩ : W) -
          ⟨v₀ - c, sub_vertexBarycenter_mem_vectorSpan hv₀⟩ ∈ L := by
        change (v - c) - (v₀ - c) ∈ vectorSpan ℝ (Fu : Set E)
        rw [show (v - c) - (v₀ - c) = v -ᵥ v₀ by rw [vsub_eq_sub]; abel]
        exact vsub_mem_vectorSpan ℝ hvF hv₀F
      have hdecomp : (⟨v - c, sub_vertexBarycenter_mem_vectorSpan hv⟩ : W) =
          (⟨v - c, sub_vertexBarycenter_mem_vectorSpan hv⟩ -
            ⟨v₀ - c, sub_vertexBarycenter_mem_vectorSpan hv₀⟩) +
          ⟨v₀ - c, sub_vertexBarycenter_mem_vectorSpan hv₀⟩ := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hdiff (Submodule.mem_span_singleton_self _)
    have hge : Module.finrank ℝ W ≤ Module.finrank ℝ L + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq L (ℝ ∙ w₀)
      rw [hsup_top, finrank_top] at h1
      have h2 : Module.finrank ℝ (ℝ ∙ w₀) ≤ 1 := by
        by_cases hw0 : w₀ = 0
        · subst hw0; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton hw0).le
      omega
    omega
  exact ⟨hF_sub, hF_ne, hF_ext, hF_verts, hcodim⟩

/-- **Facet Separation of Extreme Faces:**
for any nonempty convex extreme subset `G` of `P = convexHull ℝ V` and any `v₀ ∈ P \ G`,
there exists a facet `F ∈ polytopeFacets V` such that `G ⊆ convexHull ℝ F` and
`v₀ ∉ convexHull ℝ F`. -/
lemma exists_facet_superset_notMem {V : Finset E} (hV : V.Nonempty)
    {G : Set E} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_ext : IsExtreme ℝ (convexHull ℝ (V : Set E)) G)
    {v₀ : E} (hv₀P : v₀ ∈ convexHull ℝ (V : Set E)) (hv₀G : v₀ ∉ G) :
    ∃ F ∈ polytopeFacets V, G ⊆ convexHull ℝ (F : Set E) ∧ v₀ ∉ convexHull ℝ (F : Set E) := by
  classical
  have hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := by
    obtain ⟨g, hg⟩ := hG_ne
    have hne : v₀ ≠ g := fun h => hv₀G (h ▸ hg)
    have hmem : v₀ - g ∈ vectorSpan ℝ (V : Set E) := by
      rw [← vectorSpan_convexHull_eq]; exact vsub_mem_vectorSpan ℝ hv₀P (hG_ext.subset hg)
    have hsub_ne : (vectorSpan ℝ (V : Set E)) ≠ ⊥ := fun hbot =>
      hne (sub_eq_zero.mp (by rw [hbot, Submodule.mem_bot] at hmem; exact hmem))
    exact Nat.pos_of_ne_zero fun h0 => hsub_ne (Submodule.finrank_eq_zero.mp h0)
  set Vext := polytopeVertices V
  have hVext : Vext.Nonempty := polytopeVertices_nonempty_iff.mpr hV
  set W := vectorSpan ℝ (Vext : Set E)
  set S : Finset W := shiftedVertices Vext
  set c := vertexBarycenter Vext
  set VG : Finset E := Vext.filter (· ∈ G)
  have hG_eq : convexHull ℝ (VG : Set E) = G := by
    have h1 := convexHull_inter_eq_of_isExtreme
      (convexHull_polytopeVertices V ▸ hG_ext) hG_conv
    have hcoe : (VG : Set E) = (Vext : Set E) ∩ G := by
      ext x; simp [VG]
    rw [hcoe]
    exact h1
  have hVG_ne : VG.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hG_eq
    obtain ⟨g, hg⟩ := hG_ne; exact Set.notMem_empty g (hG_eq ▸ hg)
  set y₀ : E := vertexBarycenter VG
  have hy₀G : y₀ ∈ G := hG_eq ▸ vertexBarycenter_mem_convexHull hVG_ne
  have hy₀P : y₀ ∈ convexHull ℝ (V : Set E) := hG_ext.subset hy₀G
  set U : Finset W := facetNormals S
  set UG : Finset W := U.filter fun u : W => ⟪y₀ - c, (u : E)⟫ = 1
  -- For every `u ∈ UG`, all vertices of `VG` satisfy `⟪v - c, u⟫ = 1`, hence `G ⊆ conv F_u`.
  have hUG_sub : ∀ u ∈ UG,
      G ⊆ convexHull ℝ ((Vext.filter fun v => ⟪v - c, (u : E)⟫ = 1 : Finset E) : Set E) := by
    intro u hu
    obtain ⟨huU, hyu⟩ := Finset.mem_filter.mp hu
    have hle : ∀ v ∈ VG, 0 ≤ 1 - ⟪v - c, (u : E)⟫ := fun v hv => by
      have hvP : v ∈ convexHull ℝ (V : Set E) :=
        subset_convexHull ℝ _ (polytopeVertices_subset V (Finset.mem_filter.mp hv).1)
      linarith [((mem_convexHull_iff_facetNormals hV v).mp hvP).2 u huU]
    have hsum0 : ∑ v ∈ VG, (1 - ⟪v - c, (u : E)⟫) = 0 := by
      have hc_pos : (0 : ℝ) < (VG.card : ℝ) := Nat.cast_pos.mpr hVG_ne.card_pos
      have havg : (VG.card : ℝ)⁻¹ * ∑ v ∈ VG, ⟪v - c, (u : E)⟫ = 1 := by
        have hlin : (VG.card : ℝ)⁻¹ * ∑ v ∈ VG, ⟪v - c, (u : E)⟫ = ⟪y₀ - c, (u : E)⟫ := by
          simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            y₀, vertexBarycenter, inner_smul_left, RCLike.conj_to_real, sum_inner]
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        rw [hlin, hyu]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_eq : ∑ v ∈ VG, ⟪v - c, (u : E)⟫ = (VG.card : ℝ) := by
        have := congrArg ((VG.card : ℝ) * ·) havg
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_one] at this
      linarith
    rw [← hG_eq]
    refine convexHull_mono fun v hv => ?_
    have hv' : v ∈ VG := Finset.mem_coe.mp hv
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum0 v hv'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv').1, by linarith⟩)
  -- Suppose for contradiction that `v₀ ∈ conv F_u` (so `⟪v₀ - c, u⟫ = 1`) for all `u ∈ UG`.
  by_contra hnone
  push Not at hnone
  have hv₀_UG : ∀ u ∈ UG, ⟪v₀ - c, (u : E)⟫ = 1 := by
    intro u hu
    obtain ⟨huU, _⟩ := Finset.mem_filter.mp hu
    have hFu_mem : Vext.filter (fun v => ⟪v - c, (u : E)⟫ = 1) ∈ polytopeFacets V := by
      simp only [polytopeFacets, hdim]
      exact Finset.mem_image.mpr ⟨u, huU, rfl⟩
    have hv₀_in := hnone _ hFu_mem (hUG_sub u hu)
    have hhyper : convexHull ℝ ((Vext.filter fun v => ⟪v - c, (u : E)⟫ = 1 : Finset E) : Set E) ⊆
        {x : E | ⟪x - c, (u : E)⟫ = 1} := by
      refine convexHull_min (fun v hv => (Finset.mem_filter.mp hv).2) ?_
      intro a ha b hb s t _ _ hst
      change ⟪a - c, (u : E)⟫ = 1 at ha; change ⟪b - c, (u : E)⟫ = 1 at hb
      change ⟪(s • a + t • b) - c, (u : E)⟫ = 1
      have hcomb : (s • a + t • b) - c = s • (a - c) + t • (b - c) := by
        symm; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
      rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, ha, hb]
      linarith
    exact hhyper hv₀_in
  -- Construct `w = y₀ + ε • (y₀ - v₀) ∈ conv V` for small `ε > 0`.
  set U_strict : Finset W := U.filter fun u : W => ⟪y₀ - c, (u : E)⟫ < 1
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ U_strict,
      ⟪y₀ - c, (u : E)⟫ + ε * ⟪y₀ - v₀, (u : E)⟫ ≤ 1 := by
    by_cases hne : U_strict.Nonempty
    · let g : W → ℝ :=
        fun u => (1 - ⟪y₀ - c, (u : E)⟫) / (|⟪y₀ - v₀, (u : E)⟫| + 1)
      refine ⟨U_strict.inf' hne g, ?_, fun u hu => ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro u hu
        have hlt : ⟪y₀ - c, (u : E)⟫ < 1 := (Finset.mem_filter.mp hu).2
        exact div_pos (by linarith) (by positivity)
      · have hle_inf : U_strict.inf' hne g ≤ g u := Finset.inf'_le g hu
        have hden : 0 < |⟪y₀ - v₀, (u : E)⟫| + 1 := by positivity
        have hmul : U_strict.inf' hne g * (|⟪y₀ - v₀, (u : E)⟫| + 1) ≤ 1 - ⟪y₀ - c, (u : E)⟫ :=
          (le_div_iff₀ hden).mp hle_inf
        have hinf_pos : 0 < U_strict.inf' hne g := by
          rw [Finset.lt_inf'_iff]
          intro u' hu'; exact div_pos (by linarith [(Finset.mem_filter.mp hu').2]) (by positivity)
        have hstep : U_strict.inf' hne g * ⟪y₀ - v₀, (u : E)⟫ ≤
            U_strict.inf' hne g * (|⟪y₀ - v₀, (u : E)⟫| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hinf_pos.le
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun u hu => by simp [hne] at hu⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hε_ex
  set w : E := y₀ + ε • (y₀ - v₀)
  have hwP : w ∈ convexHull ℝ (V : Set E) := by
    rw [mem_convexHull_iff_facetNormals hV]
    have hy₀W := ((mem_convexHull_iff_facetNormals hV y₀).mp hy₀P).1
    have hv₀W := ((mem_convexHull_iff_facetNormals hV v₀).mp hv₀P).1
    refine ⟨?_, fun u hu => ?_⟩
    · have hw_sub : w - c = (y₀ - c) + ε • ((y₀ - c) - (v₀ - c)) := by
        dsimp only [w]; rw [sub_sub_sub_cancel_right]; abel
      rw [hw_sub]
      exact Submodule.add_mem _ hy₀W (Submodule.smul_mem _ ε (Submodule.sub_mem _ hy₀W hv₀W))
    · have hyu_le : ⟪y₀ - c, (u : E)⟫ ≤ 1 :=
        ((mem_convexHull_iff_facetNormals hV y₀).mp hy₀P).2 u hu
      rw [show w - c = (y₀ - c) + ε • (y₀ - v₀) by dsimp only [w]; abel,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      by_cases htight : ⟪y₀ - c, (u : E)⟫ = 1
      · have hv_eq := hv₀_UG u (Finset.mem_filter.mpr ⟨hu, htight⟩)
        have hdiff0 : ⟪y₀ - v₀, (u : E)⟫ = 0 := by
          rw [show y₀ - v₀ = (y₀ - c) - (v₀ - c) by abel, inner_sub_left, htight, hv_eq, sub_self]
        rw [hdiff0, mul_zero, add_zero, htight]
      · exact hε_le u (Finset.mem_filter.mpr ⟨hu, lt_of_le_of_ne hyu_le htight⟩)
  have hseg : y₀ ∈ openSegment ℝ w v₀ := by
    refine ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr (by linarith),
      mul_pos hε_pos (inv_pos.mpr (by linarith)), ?_, ?_⟩
    · have hne : (1 + ε : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    · dsimp only [w]
      have hne : (1 + ε : ℝ) ≠ 0 := by linarith
      rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul,
        show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp [hne], one_smul,
        show (1 + ε)⁻¹ * ε = ε * (1 + ε)⁻¹ by ring, sub_add_cancel]
  exact hv₀G (hG_ext.right_mem_of_mem_openSegment hwP hv₀P hy₀G hseg)

omit [FiniteDimensional ℝ E] in
/-- Helper: decomposing a point `x ≠ v₀` in `convexHull ℝ (insert v₀ τ)` as
`(1 - t) • v₀ + t • y` with `t ∈ (0, 1]` and `y ∈ convexHull ℝ τ`. -/
lemma mem_convexHull_insert_iff {v₀ : E} {τ : Finset E}
    {x : E} (hx : x ∈ convexHull ℝ (insert v₀ (τ : Set E))) (hne : x ≠ v₀) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (τ : Set E), x = (1 - t) • v₀ + t • y := by
  classical
  have hcoe : insert v₀ (τ : Set E) = ((insert v₀ τ : Finset E) : Set E) := by simp
  rw [hcoe, Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw0, hw1, rfl⟩
  set t : ℝ := ∑ v ∈ τ.erase v₀, w v
  have hpart : w v₀ + t = 1 := by
    have hmem : v₀ ∈ insert v₀ τ := Finset.mem_insert_self v₀ τ
    have herase : (insert v₀ τ).erase v₀ = τ.erase v₀ := Finset.erase_insert_eq_erase τ v₀
    rw [← hw1, ← Finset.add_sum_erase _ _ hmem, herase]
  have ht_nonneg : 0 ≤ t := Finset.sum_nonneg fun v hv =>
    hw0 v (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv))
  have ht_le : t ≤ 1 := by linarith [hw0 v₀ (Finset.mem_insert_self v₀ τ)]
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have ht0 : t = 0 := le_antisymm hle ht_nonneg
    have hzero : ∀ v ∈ τ.erase v₀, w v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hw0 v (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv))).mp ht0
    have hwv0 : w v₀ = 1 := by linarith
    have heq : (insert v₀ τ).centerMass w id = v₀ := by
      rw [(insert v₀ τ).centerMass_eq_of_sum_1 id hw1,
        ← Finset.add_sum_erase _ _ (Finset.mem_insert_self v₀ τ),
        Finset.erase_insert_eq_erase, hwv0, one_smul]
      have hsum0 : ∑ v ∈ τ.erase v₀, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul]
      simp [hsum0]
    exact hne heq
  let w' : E → ℝ := fun v => if v ∈ τ.erase v₀ then t⁻¹ * w v else 0
  have hw'0 : ∀ v ∈ τ, 0 ≤ w' v := fun v _ => by
    dsimp only [w']; split_ifs with hv
    · exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
        (hw0 v (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv)))
    · exact le_rfl
  have hw'1 : ∑ v ∈ τ, w' v = 1 := by
    have hsub : τ.erase v₀ ⊆ τ := Finset.erase_subset v₀ τ
    rw [← Finset.sum_subset hsub (fun v _ hv => by simp only [w', hv, ↓reduceIte])]
    have : ∑ v ∈ τ.erase v₀, w' v = t⁻¹ * ∑ v ∈ τ.erase v₀, w v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by simp only [w', hv, ↓reduceIte]
    rw [this, inv_mul_cancel₀ ht_pos.ne']
  set y : E := τ.centerMass w' id
  have hy : y ∈ convexHull ℝ (τ : Set E) := by
    rw [Finset.convexHull_eq]; exact ⟨w', hw'0, hw'1, rfl⟩
  refine ⟨t, ⟨ht_pos, ht_le⟩, y, hy, ?_⟩
  dsimp only [y]
  rw [(insert v₀ τ).centerMass_eq_of_sum_1 id hw1, τ.centerMass_eq_of_sum_1 id hw'1,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self v₀ τ), Finset.erase_insert_eq_erase]
  have hy_eq : t • ∑ v ∈ τ, w' v • v = ∑ v ∈ τ.erase v₀, w v • v := by
    have hsub : τ.erase v₀ ⊆ τ := Finset.erase_subset v₀ τ
    rw [← Finset.sum_subset hsub (fun v _ hv => by dsimp only [w']; simp [hv]), Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => by
      dsimp only [w']
      simp only [hv, ↓reduceIte, smul_smul, mul_inv_cancel_left₀ ht_pos.ne']
  have hwv0 : w v₀ = 1 - t := by linarith
  simp only [id_eq, hwv0, hy_eq]

/-- **Pulling Cone Cover:**
for any vertex `v₀ ∈ polytopeVertices V` of a positive-dimensional polytope `P = convexHull ℝ V`,
the cones `conv(insert v₀ F)` over facets `F` not containing `v₀` cover `P`. -/
lemma pulling_cover {V : Finset E} (hV : V.Nonempty)
    (hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)))
    {v₀ : E} (hv₀ : v₀ ∈ polytopeVertices V) :
    (⋃ (F ∈ polytopeFacets V) (_ : v₀ ∉ F),
      convexHull ℝ (insert v₀ (F : Set E))) = convexHull ℝ (V : Set E) := by
  classical
  set Vext := polytopeVertices V
  have hVext : Vext.Nonempty := polytopeVertices_nonempty_iff.mpr hV
  set W := vectorSpan ℝ (Vext : Set E)
  set S : Finset W := shiftedVertices Vext
  set c := vertexBarycenter Vext
  set U : Finset W := facetNormals S
  apply Set.Subset.antisymm
  · refine iUnion₂_subset fun F hF => iUnion_subset fun _ => ?_
    have hFsub := (polytopeFacets_spec hV hF).1
    rw [← convexHull_polytopeVertices V]
    refine convexHull_mono ?_
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hxF
    · exact hv₀
    · exact hFsub (Finset.mem_coe.mp hxF)
  · intro x hx
    by_cases hxv : x = v₀
    · subst hxv
      -- Pick another vertex `v₁ ≠ v₀` (exists since `hdim > 0`), and separate `v₀` from `{v₁}`.
      have hex_other : ∃ v₁ ∈ Vext, v₁ ≠ x := by
        by_contra hall; push Not at hall
        have hsub : (Vext : Set E) ⊆ {x} := fun v hv => hall v hv
        have hbot : vectorSpan ℝ (Vext : Set E) = ⊥ :=
          le_antisymm ((vectorSpan_mono ℝ hsub).trans (by simp)) bot_le
        rw [vectorSpan_polytopeVertices] at hbot
        rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨v₁, hv₁, hv₁ne⟩ := hex_other
      have hv₁_ext : IsExtreme ℝ (convexHull ℝ (V : Set E)) {v₁} := by
        have hv₁' : v₁ ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
          rw [← polytopeVertices_coe]; exact hv₁
        exact ⟨Set.singleton_subset_iff.mpr hv₁'.1, fun a ha b hb z hz hseg => by
          rw [Set.mem_singleton_iff] at hz; subst hz; exact hv₁'.2 ha hb hseg⟩
      obtain ⟨F, hF, _, hv₀F⟩ := exists_facet_superset_notMem hV (Set.singleton_nonempty v₁)
        (convex_singleton v₁) hv₁_ext (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀))
        (by simp [hv₁ne.symm])
      have hv₀_notF : x ∉ F := fun h => hv₀F (subset_convexHull ℝ _ h)
      exact mem_biUnion hF (mem_iUnion.mpr ⟨hv₀_notF,
        subset_convexHull ℝ _ (mem_insert _ _)⟩)
    · set Upos : Finset W := U.filter fun u : W => 0 < ⟪x - v₀, (u : E)⟫
      have hUpos_ne : Upos.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hray : ∀ t : ℝ, 0 ≤ t → v₀ + t • (x - v₀) ∈ convexHull ℝ (V : Set E) := fun t ht => by
          rw [mem_convexHull_iff_facetNormals hV]
          have hv₀_mem := (mem_convexHull_iff_facetNormals hV v₀).mp
            (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀))
          have hx_mem := (mem_convexHull_iff_facetNormals hV x).mp hx
          refine ⟨?_, fun u hu => ?_⟩
          · have hsub : v₀ + t • (x - v₀) - c = (v₀ - c) + t • ((x - c) - (v₀ - c)) := by
              rw [sub_sub_sub_cancel_right]; abel
            rw [hsub]
            exact Submodule.add_mem _ hv₀_mem.1
              (Submodule.smul_mem _ t (Submodule.sub_mem _ hx_mem.1 hv₀_mem.1))
          · have hle0 : ⟪x - v₀, (u : E)⟫ ≤ 0 := by
              by_contra hgt; push Not at hgt
              have : u ∈ Upos := Finset.mem_filter.mpr ⟨hu, hgt⟩
              simp [hemp] at this
            rw [show v₀ + t • (x - v₀) - c = (v₀ - c) + t • (x - v₀) by abel,
              inner_add_left, inner_smul_left, RCLike.conj_to_real]
            nlinarith [hv₀_mem.2 u hu]
        obtain ⟨R, hR⟩ := (V.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall v₀
        set t : ℝ := (max R 0 + 1) / ‖x - v₀‖
        have hnorm_pos : 0 < ‖x - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv)
        have hmem := hR (hray t (by positivity))
        rw [mem_closedBall, dist_eq_norm, show v₀ + t • (x - v₀) - v₀ = t • (x - v₀) by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hnorm_pos)] at hmem
        rw [div_mul_cancel₀ _ hnorm_pos.ne'] at hmem
        linarith [le_max_left R 0]
      let tfn : W → ℝ :=
        fun u => (1 - ⟪v₀ - c, (u : E)⟫) / ⟪x - v₀, (u : E)⟫
      obtain ⟨u_min, hu_min, hmin⟩ := Upos.exists_min_image tfn hUpos_ne
      obtain ⟨huU, hpos_u⟩ := Finset.mem_filter.mp hu_min
      set t : ℝ := tfn u_min
      have hv₀_le : ∀ u ∈ U, ⟪v₀ - c, (u : E)⟫ ≤ 1 :=
        ((mem_convexHull_iff_facetNormals hV v₀).mp
          (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀))).2
      have hx_le : ∀ u ∈ U, ⟪x - c, (u : E)⟫ ≤ 1 := ((mem_convexHull_iff_facetNormals hV x).mp hx).2
      have ht_ge1 : 1 ≤ t := by
        dsimp only [t, tfn]
        rw [one_le_div hpos_u]
        have h1 := hx_le u_min huU
        rw [show x - v₀ = (x - c) - (v₀ - c) by abel, inner_sub_left]; linarith
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      set y : E := v₀ + t • (x - v₀)
      have hyP : y ∈ convexHull ℝ (V : Set E) := by
        rw [mem_convexHull_iff_facetNormals hV]
        have hv₀W := ((mem_convexHull_iff_facetNormals hV v₀).mp
          (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀))).1
        have hxW := ((mem_convexHull_iff_facetNormals hV x).mp hx).1
        refine ⟨?_, fun u hu => ?_⟩
        · have hsub : y - c = (v₀ - c) + t • ((x - c) - (v₀ - c)) := by
            dsimp only [y]; rw [sub_sub_sub_cancel_right]; abel
          rw [hsub]
          exact Submodule.add_mem _ hv₀W (Submodule.smul_mem _ t (Submodule.sub_mem _ hxW hv₀W))
        · rw [show y - c = (v₀ - c) + t • (x - v₀) by dsimp only [y]; abel,
            inner_add_left, inner_smul_left, RCLike.conj_to_real]
          by_cases hpos : 0 < ⟪x - v₀, (u : E)⟫
          · have hle_t : t ≤ tfn u := hmin u (Finset.mem_filter.mpr ⟨hu, hpos⟩)
            have hmul := (le_div_iff₀ hpos).mp hle_t
            linarith
          · push Not at hpos; nlinarith [hv₀_le u hu]
      set Fu : Finset E := Vext.filter fun v => ⟪v - c, (u_min : E)⟫ = 1
      have hFu_mem : Fu ∈ polytopeFacets V := by
        simp only [polytopeFacets, hdim]
        exact Finset.mem_image.mpr ⟨u_min, huU, rfl⟩
      have hv₀_notFu : v₀ ∉ Fu := by
        intro hmem
        have h1 : ⟪v₀ - c, (u_min : E)⟫ = 1 := (Finset.mem_filter.mp hmem).2
        have h2 := hx_le u_min huU
        rw [show x - v₀ = (x - c) - (v₀ - c) by abel, inner_sub_left] at hpos_u
        linarith
      have hy_tight : ⟪y - c, (u_min : E)⟫ = 1 := by
        rw [show y - c = (v₀ - c) + t • (x - v₀) by dsimp only [y]; abel,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        dsimp only [t, tfn]
        rw [div_mul_cancel₀ _ hpos_u.ne']; ring
      have hy_Fu : y ∈ convexHull ℝ (Fu : Set E) := by
        let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (u_min : E)).toLinearMap
        have hf_apply : ∀ z : E, f z = ⟪z, (u_min : E)⟫ := fun z => by
          simpa [f] using real_inner_comm z (u_min : E)
        have hle_f : ∀ v ∈ (Vext : Set E), f v ≤ 1 + ⟪c, (u_min : E)⟫ := fun v hv => by
          have hv_le := ((mem_convexHull_iff_facetNormals hV v).mp
            (subset_convexHull ℝ _ (polytopeVertices_subset V hv))).2 u_min huU
          rw [hf_apply]; rw [inner_sub_left] at hv_le; linarith
        have hinter := convexHull_inter_hyperplane (Vext : Set E) f (1 + ⟪c, (u_min : E)⟫) hle_f
        rw [convexHull_polytopeVertices] at hinter
        have hset : (Vext : Set E) ∩ {z | f z = 1 + ⟪c, (u_min : E)⟫} = (Fu : Set E) := by
          ext v; simp only [mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Fu,
            Finset.mem_filter, hf_apply]
          constructor
          · rintro ⟨hv, hfv⟩; refine ⟨hv, ?_⟩; rw [inner_sub_left]; linarith
          · rintro ⟨hv, hfv⟩; refine ⟨hv, ?_⟩; rw [inner_sub_left] at hfv; linarith
        rw [← hset, ← hinter]
        refine ⟨hyP, ?_⟩
        change f y = 1 + ⟪c, (u_min : E)⟫
        rw [hf_apply]; rw [inner_sub_left] at hy_tight; linarith
      have hx_mem : x ∈ convexHull ℝ (insert v₀ (Fu : Set E)) := by
        have hx_eq : x = (1 - t⁻¹) • v₀ + t⁻¹ • y := by
          dsimp only [y]
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_smul, one_smul]
          abel
        rw [hx_eq]
        exact (convex_convexHull ℝ _).add_smul_sub_mem
          (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (Set.subset_insert _ _) hy_Fu)
          ⟨inv_nonneg.mpr ht_pos.le, inv_le_one_of_one_le₀ ht_ge1⟩ |> fun h => by
            convert h using 1; rw [sub_smul, one_smul, smul_sub]; abel
      exact mem_biUnion hFu_mem (mem_iUnion.mpr ⟨hv₀_notFu, hx_mem⟩)

/-- **Pulling Ray-Uniqueness Lemma:**
if `F₁, F₂ ∈ polytopeFacets V` both avoid `v₀`, `τ₁ ⊆ F₁`, `τ₂ ⊆ F₂`, and
`x ∈ conv(insert v₀ τ₁) ∩ conv(insert v₀ τ₂)` with `x ≠ v₀`, then `x = (1 - t) • v₀ + t • y`
for some `t ∈ (0, 1]` and `y ∈ conv(τ₁) ∩ conv(τ₂)`. -/
lemma pulling_cone_inter {V : Finset E} (hV : V.Nonempty)
    (hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)))
    {v₀ : E} (hv₀ : v₀ ∈ polytopeVertices V)
    {F₁ F₂ τ₁ τ₂ : Finset E}
    (hF₁ : F₁ ∈ polytopeFacets V) (hv₀₁ : v₀ ∉ F₁)
    (hF₂ : F₂ ∈ polytopeFacets V) (hv₀₂ : v₀ ∉ F₂)
    (hτ₁ : τ₁ ⊆ F₁) (hτ₂ : τ₂ ⊆ F₂)
    {x : E} (hx₁ : x ∈ convexHull ℝ (insert v₀ (τ₁ : Set E)))
    (hx₂ : x ∈ convexHull ℝ (insert v₀ (τ₂ : Set E))) (hne : x ≠ v₀) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E),
      x = (1 - t) • v₀ + t • y := by
  classical
  set Vext := polytopeVertices V
  set c := vertexBarycenter Vext
  obtain ⟨t₁, ht₁, y₁, hy₁, hx_eq₁⟩ := mem_convexHull_insert_iff hx₁ hne
  obtain ⟨t₂, ht₂, y₂, hy₂, hx_eq₂⟩ := mem_convexHull_insert_iff hx₂ hne
  simp only [polytopeFacets, hdim] at hF₁ hF₂
  rcases Finset.mem_image.mp hF₁ with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp hF₂ with ⟨u₂, hu₂, rfl⟩
  have hle_P : ∀ z ∈ convexHull ℝ (V : Set E),
      ∀ u ∈ facetNormals (shiftedVertices Vext), ⟪z - c, (u : E)⟫ ≤ 1 := fun z hz =>
    ((mem_convexHull_iff_facetNormals hV z).mp hz).2
  have htight_hull : ∀ (u : vectorSpan ℝ (Vext : Set E)) (τ : Finset E),
      τ ⊆ Vext.filter (fun v => ⟪v - c, (u : E)⟫ = 1) →
      ∀ y ∈ convexHull ℝ (τ : Set E), ⟪y - c, (u : E)⟫ = 1 := fun u τ hτ y hy => by
    have hsub : convexHull ℝ (τ : Set E) ⊆ {z : E | ⟪z - c, (u : E)⟫ = 1} := by
      refine convexHull_min (fun v hv => (Finset.mem_filter.mp (hτ hv)).2) ?_
      intro a ha b hb s t _ _ hst
      change ⟪a - c, (u : E)⟫ = 1 at ha; change ⟪b - c, (u : E)⟫ = 1 at hb
      change ⟪(s • a + t • b) - c, (u : E)⟫ = 1
      have hcomb : (s • a + t • b) - c = s • (a - c) + t • (b - c) := by
        symm; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
      rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, ha, hb]
      linarith
    exact hsub hy
  have hy₁_u₁ : ⟪y₁ - c, (u₁ : E)⟫ = 1 := htight_hull u₁ τ₁ hτ₁ y₁ hy₁
  have hy₂_u₂ : ⟪y₂ - c, (u₂ : E)⟫ = 1 := htight_hull u₂ τ₂ hτ₂ y₂ hy₂
  have hy₁P : y₁ ∈ convexHull ℝ (V : Set E) := by
    rw [← convexHull_polytopeVertices V]
    exact convexHull_mono (Finset.coe_subset.mpr (hτ₁.trans (Finset.filter_subset _ _))) hy₁
  have hy₂P : y₂ ∈ convexHull ℝ (V : Set E) := by
    rw [← convexHull_polytopeVertices V]
    exact convexHull_mono (Finset.coe_subset.mpr (hτ₂.trans (Finset.filter_subset _ _))) hy₂
  have hv₀_lt₁ : ⟪v₀ - c, (u₁ : E)⟫ < 1 :=
    lt_of_le_of_ne (hle_P v₀ (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀)) u₁ hu₁)
      (fun h => hv₀₁ (Finset.mem_filter.mpr ⟨hv₀, h⟩))
  have hv₀_lt₂ : ⟪v₀ - c, (u₂ : E)⟫ < 1 :=
    lt_of_le_of_ne (hle_P v₀ (subset_convexHull ℝ _ (polytopeVertices_subset V hv₀)) u₂ hu₂)
      (fun h => hv₀₂ (Finset.mem_filter.mpr ⟨hv₀, h⟩))
  have hray_eq : t₁ • (y₁ - v₀) = t₂ • (y₂ - v₀) := by
    have h1 : x - v₀ = t₁ • (y₁ - v₀) := by rw [hx_eq₁, sub_smul, one_smul, smul_sub]; abel
    have h2 : x - v₀ = t₂ • (y₂ - v₀) := by rw [hx_eq₂, sub_smul, one_smul, smul_sub]; abel
    rw [← h1, h2]
  have ht₁_le_t₂ : t₁ ≤ t₂ := by
    have h := congrArg (fun z => ⟪z, (u₁ : E)⟫) hray_eq
    have h1 : ⟪y₁ - v₀, (u₁ : E)⟫ = 1 - ⟪v₀ - c, (u₁ : E)⟫ := by
      rw [show y₁ - v₀ = (y₁ - c) - (v₀ - c) by abel, inner_sub_left, hy₁_u₁]
    have h2 : ⟪y₂ - v₀, (u₁ : E)⟫ = ⟪y₂ - c, (u₁ : E)⟫ - ⟪v₀ - c, (u₁ : E)⟫ := by
      rw [show y₂ - v₀ = (y₂ - c) - (v₀ - c) by abel, inner_sub_left]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, h1, h2] at h
    have hy₂_le : ⟪y₂ - c, (u₁ : E)⟫ ≤ 1 := hle_P y₂ hy₂P u₁ hu₁
    nlinarith [ht₂.1]
  have ht₂_le_t₁ : t₂ ≤ t₁ := by
    have h := congrArg (fun z => ⟪z, (u₂ : E)⟫) hray_eq
    have h1 : ⟪y₁ - v₀, (u₂ : E)⟫ = ⟪y₁ - c, (u₂ : E)⟫ - ⟪v₀ - c, (u₂ : E)⟫ := by
      rw [show y₁ - v₀ = (y₁ - c) - (v₀ - c) by abel, inner_sub_left]
    have h2 : ⟪y₂ - v₀, (u₂ : E)⟫ = 1 - ⟪v₀ - c, (u₂ : E)⟫ := by
      rw [show y₂ - v₀ = (y₂ - c) - (v₀ - c) by abel, inner_sub_left, hy₂_u₂]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, h1, h2] at h
    have hy₁_le : ⟪y₁ - c, (u₂ : E)⟫ ≤ 1 := hle_P y₁ hy₁P u₂ hu₂
    nlinarith [ht₁.1]
  have ht_eq : t₁ = t₂ := le_antisymm ht₁_le_t₂ ht₂_le_t₁
  have hy_eq : y₁ = y₂ := by
    rw [ht_eq] at hray_eq
    exact sub_left_injective (smul_right_injective E ht₂.1.ne' hray_eq)
  exact ⟨t₁, ht₁, y₁, ⟨hy₁, hy_eq ▸ hy₂⟩, hx_eq₁⟩

/-- Every facet `F ∈ polytopeFacets V` is cut out from `polytopeVertices V` by a supporting
hyperplane `⟪v - c, u⟫ = 1` with `⟪v - c, u⟫ ≤ 1` for all vertices. -/
lemma polytopeFacets_exists_supporting_hyperplane {V : Finset E} (hV : V.Nonempty)
    {F : Finset E} (hF : F ∈ polytopeFacets V) :
    ∃ (u c : E), ∀ v ∈ polytopeVertices V, ⟪v - c, u⟫ ≤ 1 ∧ (v ∈ F ↔ ⟪v - c, u⟫ = 1) := by
  classical
  have hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (V : Set E)) := by
    by_contra h0
    simp [polytopeFacets, h0] at hF
  simp only [polytopeFacets, hdim] at hF
  rcases Finset.mem_image.mp hF with ⟨u, hu, rfl⟩
  refine ⟨(u : E), vertexBarycenter (polytopeVertices V), fun v hv => ⟨?_, ?_⟩⟩
  · exact ((mem_convexHull_iff_facetNormals hV v).mp
      (subset_convexHull ℝ _ (polytopeVertices_subset V hv))).2 u hu
  · simp [Finset.mem_filter, hv]

end PolytopeFaceGeometry

end

end ConvexGeom
