/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.Triangulation

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Laguerre / Power Diagrams and Piecewise-Affine Conforming Triangulations

This module establishes the general convex-geometric duality between finite maxima of affine
functions (`piecewiseAffineMax`), Laguerre / power diagrams (`powerCell` / `laguerreCell`), and
their conforming simplicial subdivisions inside any bounded polyhedron `hPolyhedron H`.

## Main definitions

* `ConvexGeom.piecewiseAffineMax`: `x ↦ max_j (⟪p j, x⟫ + b j)`.
* `ConvexGeom.powerDistance`, `ConvexGeom.minPowerDistance`: weighted squared Euclidean distance
  `‖x - a j‖² - w j` and its pointwise minimum over a finite site family.
* `ConvexGeom.laguerreCell`, `ConvexGeom.powerCell`: closed polyhedral cells of the Laguerre and
  power (weighted Voronoi) diagrams.
* `ConvexGeom.clippedLaguerreHalfspaces`, `ConvexGeom.clippedLaguerreVertices`: H- and
  V-representations of Laguerre cells clipped to a bounded polyhedron `hPolyhedron H`.

## Main statements

* `ConvexGeom.norm_sq_sub_minPowerDistance`,
  `ConvexGeom.piecewiseAffineMax_eq_norm_sq_sub_minPowerDistance`: exact quadratic identity
  relating `‖x‖² - min_j (‖x - a_j‖² - w_j)` and `max_j (⟪2 a_j, x⟫ + w_j - ‖a_j‖²)`.
* `ConvexGeom.powerCell_eq_laguerreCell`: equivalence of power cells and Laguerre cells.
* `ConvexGeom.piecewiseAffineMax_eq_on_laguerreCell`: `piecewiseAffineMax p b` is affine on every
  Laguerre cell.
* `ConvexGeom.isExtreme_laguerreCell_inter`: pairwise intersections of Laguerre cells are exposed
  faces of each cell (so clipped Laguerre cells form a face-to-face polyhedral subdivision).
* `ConvexGeom.convexHull_clippedLaguerreVertices`: Minkowski–Weyl V-representation of clipped
  Laguerre cells in any bounded `hPolyhedron H`.
* `ConvexGeom.exists_conforming_triangulation_piecewiseAffineMax`: every bounded `hPolyhedron H`
  admits a conforming simplicial triangulation (via `subdivisionPullTriang`) on which
  `piecewiseAffineMax p b` is affine on every simplex, with pairwise `AEDisjoint` simplices and
  volume additivity.

## References

* [F. Aurenhammer, *Power Diagrams: Properties, Algorithms and Applications*][aurenhammer1987].
* [J. A. De Loera, J. Rambau, and F. Santos, *Triangulations*][deloera2010], §§2.2, 4.3.2.
-/

open MeasureTheory Set Finset
open scoped RealInnerProductSpace ENNReal

namespace ConvexGeom

public section

/-! ### 1. Piecewise-Affine Maxima and Power Distance Equivalence -/

section PowerEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

/-- Weighted squared Euclidean (power) distance `‖x - a j‖² - w j`. -/
@[expose]
def powerDistance (a : ι → E) (w : ι → ℝ) (j : ι) (x : E) : ℝ :=
  ‖x - a j‖ ^ 2 - w j

lemma powerDistance_eq_norm_sq_sub (a : ι → E) (w : ι → ℝ) (j : ι) (x : E) :
    powerDistance a w j x = ‖x‖ ^ 2 - (⟪(2 : ℝ) • a j, x⟫ + (w j - ‖a j‖ ^ 2)) := by
  dsimp only [powerDistance]
  rw [norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real, real_inner_comm x (a j)]
  ring

variable [Fintype ι] [Nonempty ι]

/-- Finite pointwise maximum of affine functions `x ↦ max_{j : ι} (⟪p j, x⟫ + b j)`. -/
@[expose]
noncomputable def piecewiseAffineMax (p : ι → E) (b : ι → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => ⟪p j, x⟫ + b j

/-- Pointwise minimum power distance `x ↦ min_{j : ι} (‖x - a j‖² - w j)`. -/
@[expose]
noncomputable def minPowerDistance (a : ι → E) (w : ι → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => powerDistance a w j x

lemma le_piecewiseAffineMax (p : ι → E) (b : ι → ℝ) (j : ι) (x : E) :
    ⟪p j, x⟫ + b j ≤ piecewiseAffineMax p b x :=
  Finset.le_sup' (f := fun k => ⟪p k, x⟫ + b k) (Finset.mem_univ j)

omit [InnerProductSpace ℝ E] in
lemma minPowerDistance_le (a : ι → E) (w : ι → ℝ) (j : ι) (x : E) :
    minPowerDistance a w x ≤ powerDistance a w j x :=
  Finset.inf'_le (f := fun k => powerDistance a w k x) (Finset.mem_univ j)

/-- **Power-Diagram / Piecewise-Affine Identity:**
$$\|x\|^2 - \min_{j} \bigl(\|x - a_j\|^2 - w_j\bigr)
  = \max_{j} \bigl(\langle 2 a_j, x\rangle + w_j - \|a_j\|^2\bigr).$$ -/
theorem norm_sq_sub_minPowerDistance (a : ι → E) (w : ι → ℝ) (x : E) :
    ‖x‖ ^ 2 - minPowerDistance a w x =
      piecewiseAffineMax (fun j => (2 : ℝ) • a j) (fun j => w j - ‖a j‖ ^ 2) x := by
  apply le_antisymm
  · rw [sub_le_iff_le_add]
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : ι => powerDistance a w k x)
    have hle := le_piecewiseAffineMax (fun k => (2 : ℝ) • a k) (fun k => w k - ‖a k‖ ^ 2) j x
    have hpd := powerDistance_eq_norm_sq_sub a w j x
    dsimp only [minPowerDistance]
    linarith
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hle := minPowerDistance_le a w j x
    have hpd := powerDistance_eq_norm_sq_sub a w j x
    linarith

/-- Converse quadratic identity: every finite maximum of affine functions is `‖x‖²` minus a
minimum power distance. -/
theorem piecewiseAffineMax_eq_norm_sq_sub_minPowerDistance (p : ι → E) (b : ι → ℝ) (x : E) :
    piecewiseAffineMax p b x =
      ‖x‖ ^ 2 - minPowerDistance (fun j => (2 : ℝ)⁻¹ • p j)
        (fun j => b j + ‖(2 : ℝ)⁻¹ • p j‖ ^ 2) x := by
  rw [norm_sq_sub_minPowerDistance]
  congr 1
  · ext j; rw [smul_smul]; norm_num
  · ext j; ring

lemma convexOn_piecewiseAffineMax (p : ι → E) (b : ι → ℝ) :
    ConvexOn ℝ Set.univ (piecewiseAffineMax p b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  refine Finset.sup'_le _ _ fun j _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (le_piecewiseAffineMax p b j x) hs
  have h2 := mul_le_mul_of_nonneg_left (le_piecewiseAffineMax p b j y) ht
  have h3 : (s + t) * b j = b j := by rw [hst, one_mul]
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  linarith

lemma continuous_piecewiseAffineMax (p : ι → E) (b : ι → ℝ) :
    Continuous (piecewiseAffineMax p b) := by
  have hcont : ∀ j : ι, Continuous (fun x : E => ⟪p j, x⟫ + b j) := fun j =>
    (continuous_const.inner continuous_id).add continuous_const
  have hfin : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous (fun x : E => s.sup' hs (fun j => ⟪p j, x⟫ + b j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs (by simp)
    | cons a t ha ih =>
      intro _
      by_cases ht : t.Nonempty
      · have hfn : (fun x : E => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
            (fun j => ⟪p j, x⟫ + b j)) =
            fun x => max (⟪p a, x⟫ + b a) (t.sup' ht (fun j => ⟪p j, x⟫ + b j)) := by
          ext x; exact Finset.sup'_cons ht _
        rw [hfn]
        exact (hcont a).max (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        simpa using hcont a
  exact hfin Finset.univ Finset.univ_nonempty

end PowerEquivalence

/-! ### 2. Laguerre and Power Cells -/

section LaguerreCells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

/-- Closed Laguerre cell where the `i`-th affine function `x ↦ ⟪p i, x⟫ + b i` attains the
maximum over `j : ι`. -/
@[expose]
def laguerreCell (p : ι → E) (b : ι → ℝ) (i : ι) : Set E :=
  {x : E | ∀ j : ι, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}

/-- Closed power (weighted Voronoi) cell where site `a i` with weight `w i` minimizes the power
distance `‖x - a j‖² - w j`. -/
@[expose]
def powerCell (a : ι → E) (w : ι → ℝ) (i : ι) : Set E :=
  {x : E | ∀ j : ι, powerDistance a w i x ≤ powerDistance a w j x}

lemma mem_laguerreCell {p : ι → E} {b : ι → ℝ} {i : ι} {x : E} :
    x ∈ laguerreCell p b i ↔ ∀ j : ι, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i := Iff.rfl

omit [InnerProductSpace ℝ E] in
lemma mem_powerCell {a : ι → E} {w : ι → ℝ} {i : ι} {x : E} :
    x ∈ powerCell a w i ↔ ∀ j : ι, powerDistance a w i x ≤ powerDistance a w j x := Iff.rfl

/-- Exact equivalence between power (weighted Voronoi) cells and Laguerre cells. -/
theorem powerCell_eq_laguerreCell (a : ι → E) (w : ι → ℝ) (i : ι) :
    powerCell a w i = laguerreCell (fun j => (2 : ℝ) • a j) (fun j => w j - ‖a j‖ ^ 2) i := by
  ext x
  simp only [mem_powerCell, mem_laguerreCell]
  constructor
  · intro h j
    have hi := powerDistance_eq_norm_sq_sub a w i x
    have hj := powerDistance_eq_norm_sq_sub a w j x
    linarith [h j]
  · intro h j
    have hi := powerDistance_eq_norm_sq_sub a w i x
    have hj := powerDistance_eq_norm_sq_sub a w j x
    linarith [h j]

lemma piecewiseAffineMax_eq_on_laguerreCell [Fintype ι] [Nonempty ι]
    {p : ι → E} {b : ι → ℝ} {i : ι} {x : E}
    (hx : x ∈ laguerreCell p b i) :
    piecewiseAffineMax p b x = ⟪p i, x⟫ + b i :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => hx j) (le_piecewiseAffineMax p b i x)

omit [InnerProductSpace ℝ E] in
lemma minPowerDistance_eq_on_powerCell [Fintype ι] [Nonempty ι]
    {a : ι → E} {w : ι → ℝ} {i : ι} {x : E}
    (hx : x ∈ powerCell a w i) :
    minPowerDistance a w x = powerDistance a w i x :=
  le_antisymm (minPowerDistance_le a w i x) (Finset.le_inf' _ _ fun j _ => hx j)

lemma iUnion_laguerreCell_eq_univ [Finite ι] [Nonempty ι] (p : ι → E) (b : ι → ℝ) :
    (⋃ i : ι, laguerreCell p b i) = Set.univ := by
  have : Fintype ι := Fintype.ofFinite ι
  ext x
  simp only [mem_iUnion, mem_laguerreCell, mem_univ, iff_true]
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪p j, x⟫ + b j)
    Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

lemma iUnion_powerCell_eq_univ [Finite ι] [Nonempty ι] (a : ι → E) (w : ι → ℝ) :
    (⋃ i : ι, powerCell a w i) = Set.univ := by
  simp_rw [powerCell_eq_laguerreCell]
  exact iUnion_laguerreCell_eq_univ _ _

/-- Finite H-representation of a Laguerre cell. -/
@[expose]
noncomputable def laguerreHalfspaces [Fintype ι] (p : ι → E) (b : ι → ℝ) (i : ι) :
    Finset (E × ℝ) := by
  classical exact Finset.univ.image fun j : ι => (p j - p i, b i - b j)

lemma laguerreCell_eq_hPolyhedron [Fintype ι] (p : ι → E) (b : ι → ℝ) (i : ι) :
    laguerreCell p b i = hPolyhedron (laguerreHalfspaces p b i) := by
  classical
  ext x
  simp only [mem_laguerreCell, mem_hPolyhedron, laguerreHalfspaces, Finset.mem_image,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h j
    rw [inner_sub_right, real_inner_comm (p j) x, real_inner_comm (p i) x]
    linarith [h j]
  · intro h j
    have hj := h j
    rw [inner_sub_right, real_inner_comm (p j) x, real_inner_comm (p i) x] at hj
    linarith

lemma convex_laguerreCell (p : ι → E) (b : ι → ℝ) (i : ι) :
    Convex ℝ (laguerreCell p b i) := by
  intro x hx y hy s t hs ht hst j
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx j) hs
  have h2 := mul_le_mul_of_nonneg_left (hy j) ht
  have h3 : (s + t) * b j = b j := by rw [hst, one_mul]
  have h4 : (s + t) * b i = b i := by rw [hst, one_mul]
  linarith

lemma isClosed_laguerreCell (p : ι → E) (b : ι → ℝ) (i : ι) :
    IsClosed (laguerreCell p b i) := by
  have heq : laguerreCell p b i = ⋂ j : ι, {x : E | ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i} := by
    ext x; simp [laguerreCell]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_le ((continuous_const.inner continuous_id).add continuous_const)
      ((continuous_const.inner continuous_id).add continuous_const)

/-- The intersection of two Laguerre cells `C_i ∩ C_j` is cut out from `C_i` by the supporting
hyperplane `⟪p j, x⟫ + b j = ⟪p i, x⟫ + b i`. -/
lemma laguerreCell_inter_eq_hyperplane (p : ι → E) (b : ι → ℝ) (i j : ι) :
    laguerreCell p b i ∩ laguerreCell p b j =
      laguerreCell p b i ∩ {x : E | ⟪p j, x⟫ + b j = ⟪p i, x⟫ + b i} := by
  ext x
  simp only [mem_inter_iff, mem_laguerreCell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi, hj⟩
    exact ⟨hi, le_antisymm (hi j) (hj i)⟩
  · rintro ⟨hi, heq⟩
    exact ⟨hi, fun k => (hi k).trans heq.symm.le⟩

/-- **Face-to-Face Property of Laguerre Diagrams (clipped to any set `P`):**
for any set `P : Set E`, `(P ∩ laguerreCell p b i) ∩ (P ∩ laguerreCell p b j)` is an extreme
subset of `P ∩ laguerreCell p b i`. -/
theorem isExtreme_inter_laguerreCell (P : Set E) (p : ι → E) (b : ι → ℝ) (i j : ι) :
    IsExtreme ℝ (P ∩ laguerreCell p b i)
      ((P ∩ laguerreCell p b i) ∩ (P ∩ laguerreCell p b j)) := by
  have heq : (P ∩ laguerreCell p b i) ∩ (P ∩ laguerreCell p b j) =
      (P ∩ laguerreCell p b i) ∩ {x : E | ⟪p j, x⟫ + b j = ⟪p i, x⟫ + b i} := by
    ext x
    simp only [mem_inter_iff, mem_laguerreCell, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxP, hi⟩, _, hj⟩
      exact ⟨⟨hxP, hi⟩, le_antisymm (hi j) (hj i)⟩
    · rintro ⟨⟨hxP, hi⟩, heq⟩
      exact ⟨⟨hxP, hi⟩, hxP, fun k => (hi k).trans heq.symm.le⟩
  rw [heq]
  refine ⟨inter_subset_left, ?_⟩
  rintro x ⟨hxP, hxi⟩ y ⟨_, hyi⟩ z ⟨_, hz⟩ ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨⟨hxP, hxi⟩, (hxi j).antisymm (le_of_not_gt fun hlt => ?_)⟩
  change ⟪p j, s • x + t • y⟫ + b j = ⟪p i, s • x + t • y⟫ + b i at hz
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right] at hz
  have h1 : s * (⟪p j, x⟫ + b j) < s * (⟪p i, x⟫ + b i) :=
    mul_lt_mul_of_pos_left hlt hs
  have h2 : t * (⟪p j, y⟫ + b j) ≤ t * (⟪p i, y⟫ + b i) :=
    mul_le_mul_of_nonneg_left (hyi j) ht.le
  have h3 : (s + t) * b j = b j := by rw [hst, one_mul]
  have h4 : (s + t) * b i = b i := by rw [hst, one_mul]
  linarith

theorem isExtreme_laguerreCell_inter (p : ι → E) (b : ι → ℝ) (i j : ι) :
    IsExtreme ℝ (laguerreCell p b i) (laguerreCell p b i ∩ laguerreCell p b j) := by
  simpa using isExtreme_inter_laguerreCell Set.univ p b i j

end LaguerreCells

/-! ### 3. Clipped Laguerre Subdivision and Conforming Simplicial Triangulation -/

section ClippedLaguerre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

/-- H-representation of the Laguerre cell `i` clipped to `hPolyhedron H`. -/
@[expose]
noncomputable def clippedLaguerreHalfspaces (H : Finset (E × ℝ))
    (p : ι → E) (b : ι → ℝ) (i : ι) : Finset (E × ℝ) := by
  classical exact H ∪ laguerreHalfspaces p b i

omit [FiniteDimensional ℝ E] in
lemma hPolyhedron_clippedLaguerreHalfspaces (H : Finset (E × ℝ))
    (p : ι → E) (b : ι → ℝ) (i : ι) :
    hPolyhedron (clippedLaguerreHalfspaces H p b i) = hPolyhedron H ∩ laguerreCell p b i := by
  classical
  rw [laguerreCell_eq_hPolyhedron]
  ext x
  simp only [mem_hPolyhedron, clippedLaguerreHalfspaces, Finset.mem_union, mem_inter_iff]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun ⟨h1, h2⟩ a ha => ha.elim (h1 a) (h2 a)⟩

/-- Finite vertex set of the clipped Laguerre cell `hPolyhedron H ∩ laguerreCell p b i`. -/
noncomputable def clippedLaguerreVertices (H : Finset (E × ℝ))
    (p : ι → E) (b : ι → ℝ) (i : ι) : Finset E :=
  (finite_extremePoints_hPolyhedron (clippedLaguerreHalfspaces H p b i)).toFinset

/-- Every clipped Laguerre cell in a bounded polyhedron `hPolyhedron H` is a V-polytope equal to
`convexHull ℝ (clippedLaguerreVertices H p b i)`. -/
theorem convexHull_clippedLaguerreVertices {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded (hPolyhedron H)) (p : ι → E) (b : ι → ℝ) (i : ι) :
    convexHull ℝ (clippedLaguerreVertices H p b i : Set E) =
      hPolyhedron H ∩ laguerreCell p b i := by
  have hb' : Bornology.IsBounded (hPolyhedron (clippedLaguerreHalfspaces H p b i)) := by
    rw [hPolyhedron_clippedLaguerreHalfspaces H p b i]
    exact hb.subset inter_subset_left
  rw [clippedLaguerreVertices, ← hPolyhedron_eq_convexHull_extremePoints hb',
    hPolyhedron_clippedLaguerreHalfspaces H p b i]

/-- Any two distinct affinely independent simplices meeting face-to-face are `AEDisjoint` for
Lebesgue measure. -/
theorem pairwise_aedisjoint_of_conforming [MeasurableSpace E] [BorelSpace E]
    {T : Finset (Finset E)}
    (hind : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E))
    (hinter : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) :
    (T : Set (Finset E)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure E))
        (fun σ : Finset E => convexHull ℝ (σ : Set E))) := by
  classical
  intro σ₁ hσ₁ σ₂ hσ₂ hne
  change volume (convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E)) = 0
  rw [hinter σ₁ hσ₁ σ₂ hσ₂, ← Finset.coe_inter]
  have hcard_le : ∀ σ ∈ T, σ.card ≤ Module.finrank ℝ E + 1 := by
    intro σ hσ
    rcases σ.eq_empty_or_nonempty with rfl | hneσ
    · simp
    · have hpos := hneσ.card_pos
      have h1 := (hind σ hσ).finrank_vectorSpan
        (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
      have hrange : Set.range (Subtype.val : ↥σ → E) = (σ : Set E) := by
        ext x; simp
      rw [hrange] at h1
      have h2 := Submodule.finrank_le (vectorSpan ℝ (σ : Set E))
      omega
  have hcard1 := hcard_le σ₁ hσ₁
  have hcard2 := hcard_le σ₂ hσ₂
  have hcard_lt : (σ₁ ∩ σ₂).card ≤ Module.finrank ℝ E := by
    by_contra hgt; push Not at hgt
    have hle1 : (σ₁ ∩ σ₂).card ≤ σ₁.card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (σ₁ ∩ σ₂).card ≤ σ₂.card := Finset.card_le_card Finset.inter_subset_right
    have heq1 : σ₁ ∩ σ₂ = σ₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : σ₁ ∩ σ₂ = σ₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  rcases (σ₁ ∩ σ₂).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, Finset.coe_empty, convexHull_empty, measure_empty]
  · have hvs_ne : vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) ≠ ⊤ := by
      intro htop
      have hind_sub : AffineIndependent ℝ (Subtype.val : ↥(σ₁ ∩ σ₂ : Finset E) → E) :=
        (hind σ₁ hσ₁).comp_embedding
          ⟨fun v : ↥(σ₁ ∩ σ₂ : Finset E) => (⟨v.1, Finset.inter_subset_left v.2⟩ : ↥σ₁),
            fun _ _ h => Subtype.ext (congrArg (fun x : ↥σ₁ => (x : E)) h)⟩
      have hpos := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
      have hdim_eq := hind_sub.finrank_vectorSpan
        (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
      have hrange : Set.range (Subtype.val : ↥(σ₁ ∩ σ₂ : Finset E) → E) =
          ((σ₁ ∩ σ₂ : Finset E) : Set E) := by ext x; simp
      rw [hrange, htop, finrank_top] at hdim_eq
      omega
    have hsub : convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) ⊆
        (fun v : E => x₀ + v) '' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) := by
      intro y hy
      have hy' : y - x₀ ∈ vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
        rw [← vectorSpan_convexHull_eq]
        exact vsub_mem_vectorSpan ℝ hy (subset_convexHull ℝ _ hx₀)
      exact ⟨y - x₀, hy', add_sub_cancel x₀ y⟩
    have hpre : (fun v : E => x₀ + v) '' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) =
        (fun y : E => -x₀ + y) ⁻¹' (vectorSpan ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) : Set E) := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hy; exact ⟨-x₀ + y, hy, by simp⟩
    refine measure_mono_null hsub ?_
    rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume _ hvs_ne]

/-- **Conforming Simplicial Triangulation for Piecewise-Affine Convex Functions:**
for every bounded polyhedron `P = hPolyhedron H` and every finite family of affine functions
`x ↦ ⟪p i, x⟫ + b i` (`[Fintype ι] [Nonempty ι]`), there exists a finite conforming triangulation
`T : Finset (Finset E)` of `P` into affinely independent simplices such that:
1. `⋃ σ ∈ T, conv σ = hPolyhedron H`;
2. Face-to-face conformity: `conv σ₁ ∩ conv σ₂ = conv ((σ₁ : Set E) ∩ (σ₂ : Set E))`;
3. Pairwise `AEDisjoint` for Lebesgue measure, with `volume (hPolyhedron H)` equal to the sum
   of `volume (conv σ)`;
4. On every simplex `σ ∈ T`, there is an index `i : ι` with `conv σ ⊆ laguerreCell p b i`, so
   `piecewiseAffineMax p b` agrees with `x ↦ ⟪p i, x⟫ + b i` on `conv σ`. -/
theorem exists_conforming_triangulation_piecewiseAffineMax
    [MeasurableSpace E] [BorelSpace E] [Nonempty ι]
    {H : Finset (E × ℝ)} (hb : Bornology.IsBounded (hPolyhedron H))
    (p : ι → E) (b : ι → ℝ) :
    ∃ T : Finset (Finset E),
      (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E)) ∧
      ((⋃ σ ∈ T, convexHull ℝ (σ : Set E)) = hPolyhedron H) ∧
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
          convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) ∧
      (T : Set (Finset E)).Pairwise
        (Function.onFun (AEDisjoint (volume : Measure E))
          (fun σ : Finset E => convexHull ℝ (σ : Set E))) ∧
      (volume (hPolyhedron H) = ∑ σ ∈ T, volume (convexHull ℝ (σ : Set E))) ∧
      (∀ σ ∈ T, ∃ i : ι, convexHull ℝ (σ : Set E) ⊆ laguerreCell p b i ∧
        ∀ x ∈ convexHull ℝ (σ : Set E), piecewiseAffineMax p b x = ⟪p i, x⟫ + b i) := by
  classical
  let cells : Finset (Finset E) := Finset.univ.image (clippedLaguerreVertices H p b)
  let U : Finset E := cells.biUnion polytopeVertices
  obtain ⟨rank, hinjU⟩ := exists_injOn_rank U
  have hinj : Set.InjOn rank (⋃ V ∈ cells, (polytopeVertices V : Set E)) := by
    refine hinjU.mono ?_
    intro v hv
    rcases mem_iUnion₂.mp hv with ⟨V, hV, hvV⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨V, hV, hvV⟩)
  let T : Finset (Finset E) := subdivisionPullTriang rank cells
  have hface : ∀ V₁ ∈ cells, ∀ V₂ ∈ cells,
      IsExtreme ℝ (convexHull ℝ (V₁ : Set E))
        (convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E)) := by
    intro V₁ hV₁ V₂ hV₂
    rcases Finset.mem_image.mp hV₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hV₂ with ⟨j, _, rfl⟩
    rw [convexHull_clippedLaguerreVertices hb, convexHull_clippedLaguerreVertices hb]
    exact isExtreme_inter_laguerreCell (hPolyhedron H) p b i j
  have hT_ind : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E) := by
    intro σ hσ
    rcases Finset.mem_biUnion.mp hσ with ⟨V, hV, hσV⟩
    have hinjV : Set.InjOn rank (polytopeVertices V : Set E) :=
      hinj.mono fun v hv => mem_biUnion hV hv
    exact pullTriang_affineIndependent hinjV hσV
  have hT_cov : (⋃ σ ∈ T, convexHull ℝ (σ : Set E)) = hPolyhedron H := by
    rw [subdivisionPullTriang_iUnion_eq hinj]
    ext x
    simp only [cells, mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨V, ⟨i, rfl⟩, hx⟩
      rw [convexHull_clippedLaguerreVertices hb] at hx
      exact hx.1
    · intro hxH
      have hxU : x ∈ ⋃ i : ι, laguerreCell p b i := by
        rw [iUnion_laguerreCell_eq_univ]; trivial
      rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
      refine ⟨clippedLaguerreVertices H p b i, ⟨i, rfl⟩, ?_⟩
      rw [convexHull_clippedLaguerreVertices hb]
      exact ⟨hxH, hxi⟩
  have hT_inter : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) :=
    fun σ₁ hσ₁ σ₂ hσ₂ => subdivisionPullTriang_inter_eq hface hinj hσ₁ hσ₂
  have hT_disj := pairwise_aedisjoint_of_conforming hT_ind hT_inter
  have hT_vol : volume (hPolyhedron H) = ∑ σ ∈ T, volume (convexHull ℝ (σ : Set E)) := by
    rw [← hT_cov]
    have hcov : (⋃ σ ∈ T, convexHull ℝ (σ : Set E)) =
        ⋃ σ : T, convexHull ℝ (σ.1 : Set E) := by ext x; simp
    rw [hcov]
    have hpw : Pairwise (Function.onFun (AEDisjoint (volume : Measure E))
        (fun σ : T => convexHull ℝ (σ.1 : Set E))) := fun σ₁ σ₂ hne =>
      hT_disj σ₁.2 σ₂.2 (fun h => hne (Subtype.ext h))
    rw [measure_iUnion₀ hpw (fun σ =>
        (σ.1.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet),
      tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_attach T (fun σ => volume (convexHull ℝ (σ : Set E)))]
  have hT_aff : ∀ σ ∈ T, ∃ i : ι, convexHull ℝ (σ : Set E) ⊆ laguerreCell p b i ∧
      ∀ x ∈ convexHull ℝ (σ : Set E), piecewiseAffineMax p b x = ⟪p i, x⟫ + b i := by
    intro σ hσ
    rcases Finset.mem_biUnion.mp hσ with ⟨V, hV, hσV⟩
    rcases Finset.mem_image.mp hV with ⟨i, _, rfl⟩
    have hinjV : Set.InjOn rank (polytopeVertices (clippedLaguerreVertices H p b i) : Set E) :=
      hinj.mono fun v hv => mem_biUnion hV hv
    have hsub_cell : convexHull ℝ (σ : Set E) ⊆ laguerreCell p b i := by
      have h1 : convexHull ℝ (σ : Set E) ⊆
          convexHull ℝ (clippedLaguerreVertices H p b i : Set E) := by
        rw [← pullTriang_iUnion_eq hinjV]
        exact fun y hy => mem_biUnion hσV hy
      rw [convexHull_clippedLaguerreVertices hb] at h1
      exact h1.trans inter_subset_right
    exact ⟨i, hsub_cell, fun x hx => piecewiseAffineMax_eq_on_laguerreCell (hsub_cell hx)⟩
  exact ⟨T, hT_ind, hT_cov, hT_inter, hT_disj, hT_vol, hT_aff⟩

end ClippedLaguerre

end

end ConvexGeom
