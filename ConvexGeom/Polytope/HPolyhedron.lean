/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import ConvexGeom.Polytope.Combinatorial
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# H-Polyhedra and Minkowski–Weyl `H → V` Duality

This module defines finite closed half-space intersections (`hPolyhedron`) and their active
constraint sets (`tightHalfspaces`), proves that every extreme point has spanning tight normals
and hence `hPolyhedron H` has only finitely many extreme points, and establishes the
Minkowski–Weyl `H → V` representation for bounded H-polyhedra.

Placing this module below `Polytope.Faces` and `Polytope.Polyhedral` allows polar-body extreme
point finiteness (`Polytope.Faces`) and general polyhedral duality (`Polytope.Polyhedral`) to
share a single proof.

## Main definitions

* `ConvexGeom.hPolyhedron`: finite half-space intersection `{x | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}`.
* `ConvexGeom.tightHalfspaces`: active constraints `{h ∈ H | ⟪x, h.1⟫ = h.2}` at `x`.

## Main statements

* `ConvexGeom.span_tightHalfspaces_eq_top_of_mem_extremePoints`: tight constraint normals at an
  extreme point span `E`.
* `ConvexGeom.finite_extremePoints_hPolyhedron`: every finite half-space intersection has finitely
  many extreme points.
* `ConvexGeom.hPolyhedron_eq_convexHull_extremePoints`,
  `ConvexGeom.exists_finset_convexHull_eq_hPolyhedron`: Minkowski–Weyl `H → V` theorem.
-/

open Set Finset
open scoped RealInnerProductSpace

namespace ConvexGeom

public section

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
          _ = m := by
            dsimp only [ε]; rw [mul_comm ‖v‖ M]; exact div_mul_cancel₀ m (by positivity)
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

end

end ConvexGeom
