/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.Laguerre
public import ConvexGeom.Polytope.SimplexAnalysis
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unit Cube, Conforming Triangulations, and Simplex L¹ Quadratic-Gap Transfer

This module develops three reusable polyhedral tools building on `Laguerre` and `SimplexAnalysis`:

1. **Unit cube `[0, 1]^m`:**
   `unitCube m`, `cubeHalfspaces m`, `cubeCorners m`, and `convexHull_cubeCorners`.
2. **Conforming triangulations and quadratic interpolation gap:**
   `IsNondegSimplex`, `interpGap`, `IsConformingTriangulation`, `triangVertices`,
   `triangInterpGap`, `laguerreVertices`, integral splitting over simplices, and full-dimensional
   pulling triangulations of V-polytopes and clipped Laguerre diagrams.
3. **Explicit L¹ quadratic-gap simplex transfer certificate:**
   using the test polynomial `ψ(Λ) = 2 / (m + 2) - ∑ Λ_i²` on `stdSimplexProb m`, every affine
   function `x ↦ ⟪a, x⟫ + c` on a nondegenerate `m`-simplex `conv σ` satisfies
   $$\frac{4}{(m + 2)(m + 3)(m + 4)} \int_{\operatorname{conv}\sigma} W_\sigma(x)\,dx
     \le \int_{\operatorname{conv}\sigma} \bigl|\langle a, x\rangle + c - \|x\|^2\bigr|\,dx.$$
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ConvexGeom

public section

/-! ### 1. The Unit Cube `[0, 1]^m` -/

section UnitCube

/-- The unit cube `[0, 1]^m` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

lemma mem_unitCube {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ unitCube m ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

lemma unitCube_eq_preimage (m : ℕ) :
    unitCube m = (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹' Icc 0 1 := by
  ext x; simp [unitCube, Pi.le_def, forall_and]

lemma isCompact_unitCube (m : ℕ) : IsCompact (unitCube m) := by
  have heq : unitCube m =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' Icc 0 1 := by
    rw [unitCube_eq_preimage]
    ext x
    constructor
    · intro hx; exact ⟨WithLp.ofLp x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [heq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

lemma measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  (isCompact_unitCube m).isClosed.measurableSet

lemma volume_unitCube (m : ℕ) : volume (unitCube m) = 1 := by
  rw [unitCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

lemma volume_real_unitCube (m : ℕ) : volume.real (unitCube m) = 1 := by
  simp [measureReal_def, volume_unitCube]

/-- Half-space representation of `[0, 1]^m`: `⟪x, e_i⟫ ≤ 1` and `⟪x, -e_i⟫ ≤ 0`. -/
@[expose]
noncomputable def cubeHalfspaces (m : ℕ) : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := by
  classical
  exact Finset.univ.image (fun i => (EuclideanSpace.single i (1 : ℝ), (1 : ℝ))) ∪
    Finset.univ.image (fun i => (-EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))

lemma hPolyhedron_cubeHalfspaces (m : ℕ) : hPolyhedron (cubeHalfspaces m) = unitCube m := by
  classical
  ext x
  simp only [mem_hPolyhedron, cubeHalfspaces, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, unitCube, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h i
    have h1 := h _ (Or.inl ⟨i, rfl⟩)
    have h2 := h _ (Or.inr ⟨i, rfl⟩)
    simp only [EuclideanSpace.inner_single_right, inner_neg_right, conj_trivial, one_mul]
      at h1 h2
    exact ⟨by linarith, h1⟩
  · rintro h q (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]; exact (h i).2
    · simp only [inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
        neg_nonpos]
      exact (h i).1

lemma isBounded_hPolyhedron_cubeHalfspaces (m : ℕ) :
    Bornology.IsBounded (hPolyhedron (cubeHalfspaces m)) := by
  rw [hPolyhedron_cubeHalfspaces]; exact (isCompact_unitCube m).isBounded

lemma convex_unitCube (m : ℕ) : Convex ℝ (unitCube m) := by
  rw [← hPolyhedron_cubeHalfspaces]; exact convex_hPolyhedron _

lemma interior_unitCube_nonempty (m : ℕ) : (interior (unitCube m)).Nonempty := by
  set U : Set (EuclideanSpace ℝ (Fin m)) := ⋂ i, {x | 0 < x i} ∩ {x | x i < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
  have hsub : U ⊆ unitCube m := fun x hx i => by
    have := mem_iInter.mp hx i
    exact ⟨this.1.le, this.2.le⟩
  refine ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), interior_maximal hsub hU ?_⟩
  simp only [U, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
  intro i; norm_num

/-- The `2^m` corners `{0, 1}^m` of `unitCube m`. -/
@[expose]
noncomputable def cubeCorners (m : ℕ) : Finset (EuclideanSpace ℝ (Fin m)) := by
  classical
  exact Finset.univ.image fun b : Fin m → Bool =>
    WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0)

lemma cubeCorners_subset_unitCube (m : ℕ) : (cubeCorners m : Set _) ⊆ unitCube m := by
  classical
  intro x hx
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨b, _, rfl⟩
  intro i
  change (if b i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
  split_ifs <;> norm_num

lemma card_cubeCorners_le (m : ℕ) : (cubeCorners m).card ≤ 2 ^ m := by
  classical
  calc
    (cubeCorners m).card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_image_le
    _ = 2 ^ m := by simp

/-- The unit cube `[0, 1]^m` is the convex hull of its corners `{0, 1}^m`. -/
theorem convexHull_cubeCorners (m : ℕ) :
    convexHull ℝ (cubeCorners m : Set (EuclideanSpace ℝ (Fin m))) = unitCube m := by
  classical
  apply Set.Subset.antisymm
  · exact convexHull_min (cubeCorners_subset_unitCube m) (convex_unitCube m)
  · intro x hx
    let corner : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) := fun b =>
      WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0)
    let w : (Fin m → Bool) → ℝ := fun b => ∏ i : Fin m, if b i then x i else 1 - x i
    have hw_nn : ∀ b : Fin m → Bool, 0 ≤ w b := fun b =>
      Finset.prod_nonneg fun i _ => by
        split_ifs
        · exact (hx i).1
        · linarith [(hx i).2]
    have hw_sum : ∑ b : Fin m → Bool, w b = 1 := by
      have h := Fintype.prod_sum (fun (i : Fin m) (c : Bool) => if c then x i else 1 - x i)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
        Finset.prod_const_one] at h
      exact h.symm
    have hcomb : ∑ b : Fin m → Bool, w b • corner b = x := by
      ext j
      rw [show (∑ b : Fin m → Bool, w b • corner b) j =
          ∑ b : Fin m → Bool, w b * (if b j then (1 : ℝ) else 0) by
        change (WithLp.ofLp (∑ b : Fin m → Bool,
          w b • WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0))) j = _
        simp [Finset.sum_apply]]
      let f : Fin m → Bool → ℝ := fun i c =>
        if i = j then (if c then x i else 0) else (if c then x i else 1 - x i)
      have hterm : ∀ b : Fin m → Bool,
          w b * (if b j then (1 : ℝ) else 0) = ∏ i : Fin m, f i (b i) := fun b => by
        dsimp only [w, f]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest :
            ∏ i ∈ Finset.univ.erase j,
                (if i = j then (if b i then x i else 0) else (if b i then x i else 1 - x i)) =
              ∏ i ∈ Finset.univ.erase j, (if b i then x i else 1 - x i) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest]
        cases b j <;> simp
      simp_rw [hterm]
      rw [← Fintype.prod_sum f]
      have hprod_j : ∀ i : Fin m, ∑ c : Bool, f i c = if i = j then x j else 1 := fun i => by
        simp only [f, Fintype.sum_bool]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hprod_j]
      simp
    have hmem_range : x ∈ convexHull ℝ (Set.range corner) := by
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, w, fun b _ => hw_nn b, hw_sum, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      exact hcomb
    have hrange_eq : Set.range corner = (cubeCorners m : Set _) := by
      ext y; simp [corner, cubeCorners]
    rwa [hrange_eq] at hmem_range

end UnitCube

/-! ### 2. Conforming Triangulations and Quadratic Interpolation Gap -/

section ConformingTriangulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `σ` spans a nondegenerate simplex in `E`: affinely independent with full affine span. -/
@[expose]
def IsNondegSimplex (σ : Finset E) : Prop :=
  AffineIndependent ℝ ((↑) : σ → E) ∧ affineSpan ℝ (range ((↑) : σ → E)) = ⊤

/-- The barycentric affine basis of a nondegenerate simplex. -/
@[expose]
noncomputable def IsNondegSimplex.basis {σ : Finset E} (h : IsNondegSimplex σ) :
    AffineBasis σ ℝ E :=
  ⟨(↑), h.1, h.2⟩

/-- The quadratic interpolation gap `W_σ(x) = I_σ q(x) - ‖x‖² = ∑_{v ∈ σ} λ_v(x) ‖v‖² - ‖x‖²`
of the simplex `conv σ` (and `0` if `σ` is degenerate). -/
@[expose]
noncomputable def interpGap (σ : Finset E) (x : E) : ℝ := by
  classical
  exact if h : IsNondegSimplex σ then
    ∑ v : σ, h.basis.coord v x * ‖(v : E)‖ ^ 2 - ‖x‖ ^ 2
  else 0

lemma isNondegSimplex_of_card {σ : Finset E} (hcard : σ.card = Module.finrank ℝ E + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) : IsNondegSimplex σ := by
  refine ⟨hσ, hσ.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr ?_⟩
  simp [hcard]

lemma continuous_interpGap (σ : Finset E) : Continuous (interpGap σ) := by
  classical
  unfold interpGap
  split_ifs with h
  · refine (continuous_finsetSum _ fun v _ => ?_).sub (continuous_norm.pow 2)
    exact (AffineMap.continuous_of_finiteDimensional (h.basis.coord v)).mul continuous_const
  · exact continuous_const

/-- An enumeration `Fin (m + 1) ≃ σ` of a simplex with `m + 1` vertices. -/
noncomputable def simplexEnum {α : Type*} {m : ℕ} (σ : Finset α) (hcard : σ.card = m + 1) :
    Fin (m + 1) ≃ σ :=
  (finCongr hcard.symm).trans σ.equivFin.symm

lemma range_simplexEnum {α : Type*} {m : ℕ} (σ : Finset α) (hcard : σ.card = m + 1) :
    range (fun i => (simplexEnum σ hcard i : α)) = (σ : Set α) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact (simplexEnum σ hcard i).property
  · intro hx; exact ⟨(simplexEnum σ hcard).symm ⟨x, hx⟩, by simp⟩

omit [FiniteDimensional ℝ E] in
lemma affineIndependent_simplexEnum {m : ℕ} {σ : Finset E} (hcard : σ.card = m + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) :
    AffineIndependent ℝ (fun i => (simplexEnum σ hcard i : E)) :=
  hσ.comp_embedding (simplexEnum σ hcard).toEmbedding

/-- `interpGap` in barycentric coordinates:
`interpGap σ (∑ Λ_i v_i) = simplexQuadGap v Λ`. -/
theorem interpGap_simplexBaryMap {m : ℕ} (hm : Module.finrank ℝ E = m) {σ : Finset E}
    (hcard : σ.card = m + 1) (hσ : AffineIndependent ℝ ((↑) : σ → E)) (y : Fin m → ℝ) :
    interpGap σ (simplexBaryMap (fun i => (simplexEnum σ hcard i : E)) y) =
      simplexQuadGap (fun i => (simplexEnum σ hcard i : E)) (baryCoords m y) := by
  classical
  set e := simplexEnum σ hcard
  set v : Fin (m + 1) → E := fun i => (e i : E)
  have hnd : IsNondegSimplex σ := isNondegSimplex_of_card (by omega) hσ
  set B := hnd.basis
  have hB : ∀ s : σ, B s = (s : E) := fun _ => rfl
  set w : σ → ℝ := fun s => baryCoords m y (e.symm s)
  have hw : ∑ s, w s = 1 := by
    rw [← sum_baryCoords m y]
    exact (e.sum_comp (fun s => baryCoords m y (e.symm s))).symm.trans (by simp)
  have hx : simplexBaryMap v y = Finset.univ.affineCombination ℝ B w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, simplexBaryMap,
      ← e.sum_comp (fun s => w s • B s)]
    simp [w, hB, v]
  have hcoord : ∀ s : σ, B.coord s (simplexBaryMap v y) = w s := fun s => by
    rw [hx]; exact B.coord_apply_combination_of_mem (Finset.mem_univ s) hw
  rw [interpGap]
  simp only [hnd, ↓reduceDIte]
  simp_rw [show hnd.basis = B from rfl, hcoord]
  rw [simplexQuadGap, ← e.sum_comp (fun s => w s * ‖(s : E)‖ ^ 2)]
  simp [w, v, simplexBaryMap]

/-- On `conv σ`, `interpGap σ x` dominates `min_{v ∈ V} ‖x - v‖²` for any superset `σ ⊆ V`. -/
theorem inf_dist_sq_le_interpGap {σ V : Finset E}
    (hcard : σ.card = Module.finrank ℝ E + 1) (hσ : AffineIndependent ℝ ((↑) : σ → E))
    (hV : V.Nonempty) (hσV : σ ⊆ V) {x : E} (hx : x ∈ convexHull ℝ (σ : Set E)) :
    V.inf' hV (fun v => ‖x - v‖ ^ 2) ≤ interpGap σ x := by
  set m := Module.finrank ℝ E
  set v : Fin (m + 1) → E := fun i => (simplexEnum σ hcard i : E)
  have hx' : x ∈ simplexBaryMap v '' solidSimplex m := by
    rw [image_solidSimplex_simplexBaryMap, range_simplexEnum]
    exact hx
  rcases hx' with ⟨y, hy, rfl⟩
  rw [interpGap_simplexBaryMap rfl hcard hσ y,
    simplexQuadGap_eq_sum_dist_sq v (sum_baryCoords m y)]
  calc
    V.inf' hV (fun u => ‖simplexBaryMap v y - u‖ ^ 2)
      = (∑ i : Fin (m + 1), baryCoords m y i) *
          V.inf' hV (fun u => ‖simplexBaryMap v y - u‖ ^ 2) := by
          rw [sum_baryCoords, one_mul]
    _ = ∑ i : Fin (m + 1),
          baryCoords m y i * V.inf' hV (fun u => ‖simplexBaryMap v y - u‖ ^ 2) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin (m + 1), baryCoords m y i * ‖simplexBaryMap v y - v i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ?_ (baryCoords_nonneg_of_mem hy i)
        exact Finset.inf'_le (fun u => ‖simplexBaryMap v y - u‖ ^ 2)
          (hσV (simplexEnum σ hcard i).property)

/-- `interpGap σ x ≥ 0` on `conv σ`. -/
lemma interpGap_nonneg {σ : Finset E} (hcard : σ.card = Module.finrank ℝ E + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) {x : E} (hx : x ∈ convexHull ℝ (σ : Set E)) :
    0 ≤ interpGap σ x := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hle := inf_dist_sq_le_interpGap hcard hσ hσne Finset.Subset.rfl hx
  exact le_trans (Finset.le_inf' hσne _ fun _ _ => sq_nonneg _) hle

/-- `T` conformingly triangulates `D ⊆ E` into full-dimensional simplices meeting face to face. -/
structure IsConformingTriangulation (D : Set E) (T : Finset (Finset E)) : Prop where
  /-- Every simplex has `finrank ℝ E + 1` vertices. -/
  card_eq : ∀ σ ∈ T, σ.card = Module.finrank ℝ E + 1
  /-- Every simplex has affinely independent vertices. -/
  affineIndependent : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E)
  /-- The simplices cover `D`. -/
  iUnion_eq : ⋃ σ ∈ T, convexHull ℝ (σ : Set E) = D
  /-- Any two simplices meet along the convex hull of their common vertices. -/
  inter_eq : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
      convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))

/-- The vertex set `𝒯^(0)` of a triangulation `T`. -/
@[expose]
noncomputable def triangVertices {α : Type*} (T : Finset (Finset α)) : Finset α := by
  classical exact T.biUnion id

lemma mem_triangVertices {α : Type*} {T : Finset (Finset α)} {v : α} :
    v ∈ triangVertices T ↔ ∃ σ ∈ T, v ∈ σ := by
  classical simp [triangVertices]

lemma subset_triangVertices {α : Type*} {T : Finset (Finset α)} {σ : Finset α} (hσ : σ ∈ T) :
    σ ⊆ triangVertices T := by
  classical exact Finset.subset_biUnion_of_mem id hσ

/-- The piecewise quadratic interpolation gap `I_𝒯 q - q` of a triangulation `T`. -/
@[expose]
noncomputable def triangInterpGap (T : Finset (Finset E)) (x : E) : ℝ := by
  classical
  exact if h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set E) then interpGap h.choose x else 0

/-- All vertices of the clipped Laguerre diagram of `piecewiseAffineMax p b` in `hPolyhedron H`. -/
@[expose]
noncomputable def laguerreVertices {ι : Type*} [Fintype ι] (H : Finset (E × ℝ))
    (p : ι → E) (b : ι → ℝ) : Finset E := by
  classical exact Finset.univ.biUnion (clippedLaguerreVertices H p b)

lemma mem_laguerreVertices {ι : Type*} [Fintype ι] {H : Finset (E × ℝ)}
    {p : ι → E} {b : ι → ℝ} {v : E} :
    v ∈ laguerreVertices H p b ↔ ∃ i : ι, v ∈ clippedLaguerreVertices H p b i := by
  classical simp [laguerreVertices]

omit [FiniteDimensional ℝ E] in
lemma IsConformingTriangulation.convexHull_subset {D : Set E} {T : Finset (Finset E)}
    (hT : IsConformingTriangulation D T) {σ : Finset E} (hσ : σ ∈ T) :
    convexHull ℝ (σ : Set E) ⊆ D := by
  rw [← hT.iUnion_eq]; exact fun _ hx => mem_iUnion₂.mpr ⟨σ, hσ, hx⟩

section MeasureTriangulation

variable [MeasurableSpace E] [BorelSpace E]

lemma IsConformingTriangulation.aedisjoint {D : Set E} {T : Finset (Finset E)}
    (hT : IsConformingTriangulation D T) :
    (T : Set (Finset E)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure E))
        fun σ : Finset E => convexHull ℝ (σ : Set E)) :=
  pairwise_aedisjoint_of_conforming hT.affineIndependent hT.inter_eq

/-- Integrals over `D` split as the sum over simplices of a conforming triangulation `T`. -/
theorem IsConformingTriangulation.setIntegral_eq_sum {D : Set E} {T : Finset (Finset E)}
    (hT : IsConformingTriangulation D T) {f : E → ℝ}
    (hf : ∀ σ ∈ T, IntegrableOn f (convexHull ℝ (σ : Set E))) :
    ∫ x in D, f x = ∑ σ ∈ T, ∫ x in convexHull ℝ (σ : Set E), f x := by
  rw [← hT.iUnion_eq]
  have hcov : (⋃ σ ∈ T, convexHull ℝ (σ : Set E)) =
      ⋃ σ : T, convexHull ℝ (σ.val : Set E) := by ext x; simp
  set s : T → Set E := fun σ => convexHull ℝ (σ.val : Set E)
  have hm : ∀ σ : T, NullMeasurableSet (s σ) volume :=
    fun σ => (σ.val.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint (volume : Measure E)) s) :=
    fun σ₁ σ₂ hne => hT.aedisjoint σ₁.property σ₂.property (fun h => hne (Subtype.ext h))
  have hfi : IntegrableOn f (⋃ σ, s σ) volume :=
    integrableOn_finite_iUnion.mpr fun σ => hf σ.val σ.property
  rw [hcov, integral_iUnion_ae hm hd hfi, tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach T (fun σ => ∫ x in convexHull ℝ (σ : Set E), f x)

lemma IsConformingTriangulation.triangInterpGap_ae_eq {D : Set E} {T : Finset (Finset E)}
    (hT : IsConformingTriangulation D T) {σ : Finset E} (hσ : σ ∈ T) :
    ∀ᵐ x, x ∈ convexHull ℝ (σ : Set E) → triangInterpGap T x = interpGap σ x := by
  classical
  set N := ⋃ τ ∈ T.erase σ, convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E)
  have hN : volume N = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun τ hτ =>
      hT.aedisjoint hσ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with x hxN hx
  have hex : ∃ τ ∈ T, x ∈ convexHull ℝ (τ : Set E) := ⟨σ, hσ, hx⟩
  rw [triangInterpGap]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hτT, hxτ⟩ := hex.choose_spec
  by_cases hτσ : hex.choose = σ
  · rw [hτσ]
  · refine absurd (mem_iUnion₂.mpr ⟨hex.choose, Finset.mem_erase.mpr ⟨hτσ, hτT⟩, ?_⟩) hxN
    exact (show x ∈ convexHull ℝ (σ : Set E) ∩ convexHull ℝ (hex.choose : Set E) from ⟨hx, hxτ⟩)

/-- `∫_D triangInterpGap T = ∑_{σ ∈ T} ∫_{conv σ} interpGap σ`. -/
theorem IsConformingTriangulation.setIntegral_triangInterpGap {D : Set E} {T : Finset (Finset E)}
    (hT : IsConformingTriangulation D T) :
    ∫ x in D, triangInterpGap T x =
      ∑ σ ∈ T, ∫ x in convexHull ℝ (σ : Set E), interpGap σ x := by
  have hint : ∀ σ : Finset E, IntegrableOn (interpGap σ) (convexHull ℝ (σ : Set E)) := fun σ =>
    (continuous_interpGap σ).continuousOn.integrableOn_compact
      (σ.finite_toSet.isCompact_convexHull ℝ)
  have hae : ∀ σ ∈ T, triangInterpGap T =ᵐ[volume.restrict (convexHull ℝ (σ : Set E))]
      interpGap σ := fun σ hσ =>
    (ae_restrict_iff' (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet).mpr
      (hT.triangInterpGap_ae_eq hσ)
  rw [hT.setIntegral_eq_sum fun σ hσ => (hint σ).congr_fun_ae (hae σ hσ).symm]
  exact Finset.sum_congr rfl fun σ hσ => integral_congr_ae (hae σ hσ)

/-- Nonnegativity of `∫_D triangInterpGap T` for any conforming triangulation `T`. -/
lemma IsConformingTriangulation.setIntegral_triangInterpGap_nonneg {D : Set E}
    {T : Finset (Finset E)} (hT : IsConformingTriangulation D T) :
    0 ≤ ∫ x in D, triangInterpGap T x := by
  rw [hT.setIntegral_triangInterpGap]
  exact Finset.sum_nonneg fun σ hσ =>
    setIntegral_nonneg (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
      fun _ hx => interpGap_nonneg (hT.card_eq σ hσ) (hT.affineIndependent σ hσ) hx

/-- Filtering an affinely independent conforming cover of a closed convex set with nonempty
interior to full-dimensional simplices preserves coverage. -/
private lemma filter_fullDim_conforming {D : Set E} (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hDint : (interior D).Nonempty) {T₀ : Finset (Finset E)}
    (hind : ∀ σ ∈ T₀, AffineIndependent ℝ ((↑) : σ → E))
    (hcov : (⋃ σ ∈ T₀, convexHull ℝ (σ : Set E)) = D)
    (hinter : ∀ σ₁ ∈ T₀, ∀ σ₂ ∈ T₀,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) :
    IsConformingTriangulation D (T₀.filter fun σ => σ.card = Module.finrank ℝ E + 1) := by
  classical
  set T := T₀.filter fun σ => σ.card = Module.finrank ℝ E + 1
  have hTsub : T ⊆ T₀ := Finset.filter_subset _ _
  refine ⟨fun σ hσ => (Finset.mem_filter.mp hσ).2, fun σ hσ => hind σ (hTsub hσ), ?_,
    fun σ₁ h₁ σ₂ h₂ => hinter σ₁ (hTsub h₁) σ₂ (hTsub h₂)⟩
  apply Set.Subset.antisymm
  · rw [← hcov]; exact biUnion_subset_biUnion_left fun σ hσ => hTsub hσ
  · set A := ⋃ σ ∈ T, convexHull ℝ (σ : Set E)
    set N := ⋃ σ ∈ T₀.filter (fun σ => σ.card ≠ Module.finrank ℝ E + 1),
      convexHull ℝ (σ : Set E)
    have hA_cl : IsClosed A :=
      isClosed_biUnion_finset fun σ _ => (σ.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hN_null : volume N = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun σ hσ => ?_
      obtain ⟨hσ0, hσc⟩ := Finset.mem_filter.mp hσ
      have hne : affineSpan ℝ (range ((↑) : σ → E)) ≠ ⊤ := fun htop =>
        hσc (by simpa using (hind σ hσ0).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop)
      refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume _ hne)
      have hr : range ((↑) : σ → E) = (σ : Set E) := by ext x; simp
      rw [hr]; exact convexHull_subset_affineSpan _
    have hDsub : D ⊆ A ∪ N := by
      rw [← hcov]
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨σ, hσ, hxσ⟩
      by_cases hc : σ.card = Module.finrank ℝ E + 1
      · exact Or.inl (mem_biUnion (Finset.mem_filter.mpr ⟨hσ, hc⟩) hxσ)
      · exact Or.inr (mem_biUnion (Finset.mem_filter.mpr ⟨hσ, hc⟩) hxσ)
    have hint_sub : interior D ⊆ A := by
      intro x hx
      by_contra hxA
      have hW : IsOpen (interior D ∩ Aᶜ) := isOpen_interior.inter hA_cl.isOpen_compl
      have hsubN : interior D ∩ Aᶜ ⊆ N := fun y ⟨hy1, hy2⟩ =>
        (hDsub (interior_subset hy1)).resolve_left hy2
      exact (hW.measure_pos volume ⟨x, hx, hxA⟩).ne' (measure_mono_null hsubN hN_null)
    have hcl : closure (interior D) = D := by
      rw [hDconv.closure_interior_eq_closure_of_nonempty_interior hDint, hDcl.closure_eq]
    rw [← hcl]
    exact closure_minimal hint_sub hA_cl

/-- Every V-polytope `conv V` with nonempty interior admits a full-dimensional conforming
triangulation using only vertices in `V`. -/
theorem exists_conforming_triangulation_convexHull {V : Finset E}
    (hint : (interior (convexHull ℝ (V : Set E))).Nonempty) :
    ∃ T : Finset (Finset E),
      IsConformingTriangulation (convexHull ℝ (V : Set E)) T ∧ triangVertices T ⊆ V := by
  classical
  obtain ⟨rank, hinj⟩ := exists_injOn_rank (polytopeVertices V)
  let T₀ := pullTriang rank V
  have hT := filter_fullDim_conforming (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed hint
    (fun _ hσ => pullTriang_affineIndependent hinj hσ)
    (pullTriang_iUnion_eq hinj)
    (fun _ h₁ _ h₂ => pullTriang_inter_eq hinj h₁ h₂)
  refine ⟨_, hT, ?_⟩
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨σ, hσ, hvσ⟩
  exact polytopeVertices_subset V
    (pullTriang_subset_vertices hinj (Finset.filter_subset _ _ hσ) hvσ)

/-- Full-dimensional conforming pulling triangulation of the clipped Laguerre diagram of
`piecewiseAffineMax p b` on any bounded `hPolyhedron H` with nonempty interior, with vertex set
contained in `laguerreVertices H p b`. -/
theorem exists_conforming_triangulation_piecewiseAffineMax_fullDim {ι : Type*} [Fintype ι]
    [Nonempty ι] {H : Finset (E × ℝ)} (hb : Bornology.IsBounded (hPolyhedron H))
    (hint : (interior (hPolyhedron H)).Nonempty) (p : ι → E) (b : ι → ℝ) :
    ∃ T : Finset (Finset E),
      IsConformingTriangulation (hPolyhedron H) T ∧
      triangVertices T ⊆ laguerreVertices H p b ∧
      ∀ σ ∈ T, ∃ i : ι, convexHull ℝ (σ : Set E) ⊆ laguerreCell p b i ∧
        ∀ x ∈ convexHull ℝ (σ : Set E), piecewiseAffineMax p b x = ⟪p i, x⟫ + b i := by
  classical
  let cells : Finset (Finset E) := Finset.univ.image (clippedLaguerreVertices H p b)
  let U : Finset E := cells.biUnion polytopeVertices
  obtain ⟨rank, hinjU⟩ := exists_injOn_rank U
  have hinj : Set.InjOn rank (⋃ V ∈ cells, (polytopeVertices V : Set E)) :=
    hinjU.mono fun v hv => by
      rcases mem_iUnion₂.mp hv with ⟨V, hV, hvV⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨V, hV, hvV⟩)
  let T₀ : Finset (Finset E) := subdivisionPullTriang rank cells
  have hface : ∀ V₁ ∈ cells, ∀ V₂ ∈ cells,
      IsExtreme ℝ (convexHull ℝ (V₁ : Set E))
        (convexHull ℝ (V₁ : Set E) ∩ convexHull ℝ (V₂ : Set E)) := by
    intro V₁ hV₁ V₂ hV₂
    rcases Finset.mem_image.mp hV₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hV₂ with ⟨j, _, rfl⟩
    rw [convexHull_clippedLaguerreVertices hb, convexHull_clippedLaguerreVertices hb]
    exact isExtreme_inter_laguerreCell (hPolyhedron H) p b i j
  have hT_ind : ∀ σ ∈ T₀, AffineIndependent ℝ ((↑) : σ → E) := fun σ hσ => by
    rcases Finset.mem_biUnion.mp hσ with ⟨V, hV, hσV⟩
    exact pullTriang_affineIndependent (hinj.mono fun _ hv => mem_biUnion hV hv) hσV
  have hT_cov : (⋃ σ ∈ T₀, convexHull ℝ (σ : Set E)) = hPolyhedron H := by
    rw [subdivisionPullTriang_iUnion_eq hinj]
    ext x
    simp only [cells, mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨V, ⟨i, rfl⟩, hx⟩
      rw [convexHull_clippedLaguerreVertices hb] at hx; exact hx.1
    · intro hxH
      have hxU : x ∈ ⋃ i : ι, laguerreCell p b i := by rw [iUnion_laguerreCell_eq_univ]; trivial
      rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
      refine ⟨clippedLaguerreVertices H p b i, ⟨i, rfl⟩, ?_⟩
      rw [convexHull_clippedLaguerreVertices hb]; exact ⟨hxH, hxi⟩
  have hT := filter_fullDim_conforming (convex_hPolyhedron H) (isClosed_hPolyhedron H) hint
    hT_ind hT_cov (fun _ h₁ _ h₂ => subdivisionPullTriang_inter_eq hface hinj h₁ h₂)
  refine ⟨_, hT, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨σ, hσ, hvσ⟩
    rcases Finset.mem_biUnion.mp (Finset.filter_subset _ _ hσ) with ⟨V, hV, hσV⟩
    rcases Finset.mem_image.mp hV with ⟨i, _, rfl⟩
    have hvV := polytopeVertices_subset _
      (pullTriang_subset_vertices (hinj.mono fun _ hw => mem_biUnion hV hw) hσV hvσ)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvV⟩
  · intro σ hσ
    rcases Finset.mem_biUnion.mp (Finset.filter_subset _ _ hσ) with ⟨V, hV, hσV⟩
    rcases Finset.mem_image.mp hV with ⟨i, _, rfl⟩
    have hsub : convexHull ℝ (σ : Set E) ⊆ laguerreCell p b i := by
      have h1 : convexHull ℝ (σ : Set E) ⊆
          convexHull ℝ (clippedLaguerreVertices H p b i : Set E) := by
        rw [← pullTriang_iUnion_eq (hinj.mono fun _ hw => mem_biUnion hV hw)]
        exact fun _ hy => mem_biUnion hσV hy
      rw [convexHull_clippedLaguerreVertices hb] at h1
      exact h1.trans inter_subset_right
    exact ⟨i, hsub, fun _ hx => piecewiseAffineMax_eq_on_laguerreCell (hsub hx)⟩

end MeasureTriangulation

end ConformingTriangulation

/-! ### 3. Explicit L¹ Quadratic-Gap Simplex Transfer Certificate -/

section SimplexL1Transfer

/-- Elementary polynomial test function `ψ(y) = 2 / (m + 2) - ∑_i Λ_i(y)²` on the standard
`m`-simplex. It satisfies `|ψ| ≤ 1`, `E[ψ] = 0`, `E[Λ_i ψ] = 0`, and
`E[Λ_i Λ_j ψ] = (4 / ((m + 2)(m + 3)(m + 4))) E[Λ_i Λ_j]` for `i ≠ j`. -/
@[expose]
noncomputable def simplexTestPoly (m : ℕ) (y : Fin m → ℝ) : ℝ :=
  2 / ((m : ℝ) + 2) - ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2

private lemma continuous_simplexTestPoly (m : ℕ) : Continuous (simplexTestPoly m) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).pow 2)

private lemma integral_comp_baryPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    ∫ y, f (baryPerm m σ y) ∂(stdSimplexProb m) = ∫ y, f y ∂(stdSimplexProb m) := by
  have hmp := measurePreserving_baryPerm_stdSimplexProb m σ
  have h := integral_map (μ := stdSimplexProb m) hmp.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [hmp.map_eq] at h
  exact h.symm

private lemma abs_simplexTestPoly_le_one {m : ℕ} {y : Fin m → ℝ} (hy : y ∈ solidSimplex m) :
    |simplexTestPoly m y| ≤ 1 := by
  have hnn : ∀ i : Fin (m + 1), 0 ≤ baryCoords m y i := baryCoords_nonneg_of_mem hy
  have hle1 : ∀ i : Fin (m + 1), baryCoords m y i ≤ 1 := baryCoords_le_one_of_mem hy
  have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum_le : ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2 ≤ 1 := by
    calc
      ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2
        ≤ ∑ i : Fin (m + 1), baryCoords m y i :=
          Finset.sum_le_sum fun i _ => by nlinarith [hnn i, hle1 i]
      _ = 1 := sum_baryCoords m y
  have h2m : 0 ≤ 2 / ((m : ℝ) + 2) ∧ 2 / ((m : ℝ) + 2) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  rw [simplexTestPoly, abs_le]
  constructor <;> linarith

private lemma simplexTestPoly_baryPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (y : Fin m → ℝ) :
    simplexTestPoly m (baryPerm m σ y) = simplexTestPoly m y := by
  unfold simplexTestPoly
  congr 1
  simp_rw [baryCoords_baryPerm]
  exact Equiv.sum_comp σ fun i => (baryCoords m y i) ^ 2

private lemma integral_simplexTestPoly_eq_zero (m : ℕ) :
    ∫ y, simplexTestPoly m y ∂(stdSimplexProb m) = 0 := by
  have hint : Integrable (fun y : Fin m → ℝ => ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2)
      (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous
      (continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).pow 2)
  have hint_i : ∀ i : Fin (m + 1),
      Integrable (fun y : Fin m → ℝ => (baryCoords m y i) ^ 2) (stdSimplexProb m) := fun i =>
    integrable_stdSimplexProb_of_continuous (f := fun y => (baryCoords m y i) ^ 2)
      ((continuous_baryCoords m i).pow 2)
  rw [show simplexTestPoly m = fun y => 2 / ((m : ℝ) + 2) -
      ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2 from rfl,
    integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => hint_i i]
  simp_rw [integral_baryCoords_sq_stdSimplexProb]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hm1, hm2]
  ring

private lemma integral_baryCoords_mul_simplexTestPoly_eq_zero (m : ℕ) (i : Fin (m + 1)) :
    ∫ y, baryCoords m y i * simplexTestPoly m y ∂(stdSimplexProb m) = 0 := by
  have heq : ∀ j : Fin (m + 1),
      ∫ y, baryCoords m y j * simplexTestPoly m y ∂(stdSimplexProb m) =
        ∫ y, baryCoords m y i * simplexTestPoly m y ∂(stdSimplexProb m) := fun j => by
    let σ := Equiv.swap i j
    have h := integral_comp_baryPerm σ
      (f := fun y => baryCoords m y i * simplexTestPoly m y)
      ((continuous_baryCoords m i).mul (continuous_simplexTestPoly m))
    have hpt : ∀ y, baryCoords m (baryPerm m σ y) i * simplexTestPoly m (baryPerm m σ y) =
        baryCoords m y j * simplexTestPoly m y := fun y => by
      rw [baryCoords_baryPerm, simplexTestPoly_baryPerm, Equiv.swap_apply_left]
    simp_rw [hpt] at h
    exact h
  have hint_j : ∀ j : Fin (m + 1),
      Integrable (fun y : Fin m → ℝ => baryCoords m y j * simplexTestPoly m y)
        (stdSimplexProb m) := fun j =>
    integrable_stdSimplexProb_of_continuous
      (f := fun y => baryCoords m y j * simplexTestPoly m y)
      ((continuous_baryCoords m j).mul (continuous_simplexTestPoly m))
  have hsum : ∑ j : Fin (m + 1),
      ∫ y, baryCoords m y j * simplexTestPoly m y ∂(stdSimplexProb m) = 0 := by
    rw [← integral_finsetSum _ fun j _ => hint_j j]
    have hpt : ∀ y : Fin m → ℝ,
        ∑ j : Fin (m + 1), baryCoords m y j * simplexTestPoly m y = simplexTestPoly m y := by
      intro y; rw [← Finset.sum_mul, sum_baryCoords, one_mul]
    simp_rw [hpt]
    exact integral_simplexTestPoly_eq_zero m
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

private lemma integral_simplexTestPoly_sq (m : ℕ) :
    ∫ y, (simplexTestPoly m y) ^ 2 ∂(stdSimplexProb m) =
      4 * (m : ℝ) / (((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  set c : ℝ := 2 / ((m : ℝ) + 2)
  set S : (Fin m → ℝ) → ℝ := fun y => ∑ i : Fin (m + 1), (baryCoords m y i) ^ 2
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun i _ => (continuous_baryCoords m i).pow 2
  have hS_int : ∫ y, S y ∂(stdSimplexProb m) = c := by
    have h0 := integral_simplexTestPoly_eq_zero m
    rw [show simplexTestPoly m = fun y => c - S y from rfl,
      integral_sub (integrable_const _) (integrable_stdSimplexProb_of_continuous hS_cont),
      integral_const, probReal_univ, one_smul] at h0
    linarith
  have hsq_exp : ∀ y, (simplexTestPoly m y) ^ 2 = c ^ 2 - 2 * c * S y + (S y) ^ 2 := fun y => by
    dsimp only [simplexTestPoly, c, S]; ring
  simp_rw [hsq_exp]
  have hint1 : Integrable (fun y : Fin m → ℝ => c ^ 2 - 2 * c * S y) (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous (f := fun y => c ^ 2 - 2 * c * S y)
      (continuous_const.sub (continuous_const.mul hS_cont))
  have hint2 : Integrable (fun y : Fin m → ℝ => (S y) ^ 2) (stdSimplexProb m) :=
    integrable_stdSimplexProb_of_continuous (f := fun y => (S y) ^ 2) (hS_cont.pow 2)
  rw [integral_add hint1 hint2,
    integral_sub (integrable_const _)
      (integrable_stdSimplexProb_of_continuous (f := fun y => 2 * c * S y)
        (continuous_const.mul hS_cont)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hS_int]
  have hS2 : ∫ y, (S y) ^ 2 ∂(stdSimplexProb m) =
      4 * ((m : ℝ) + 6) / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
    have hpt : ∀ y, (S y) ^ 2 =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2 := fun y => by
      dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => integrable_stdSimplexProb_of_continuous
      (f := fun y => ∑ j : Fin (m + 1), (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2)
      (continuous_finsetSum _ fun j _ =>
        ((continuous_baryCoords m i).pow 2).mul ((continuous_baryCoords m j).pow 2))]
    have hinner : ∀ i : Fin (m + 1),
        ∫ y, (∑ j : Fin (m + 1), (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2)
            ∂(stdSimplexProb m) =
          (24 + 4 * (m : ℝ)) /
            (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := fun i => by
      rw [integral_finsetSum _ fun j _ => integrable_stdSimplexProb_of_continuous
        (f := fun y => (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2)
        (((continuous_baryCoords m i).pow 2).mul ((continuous_baryCoords m j).pow 2)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ∫ y, (baryCoords m y i) ^ 2 * (baryCoords m y i) ^ 2 ∂(stdSimplexProb m) =
          24 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
        simpa [pow_succ, mul_assoc] using integral_baryCoords_pow_four_stdSimplexProb m i
      have hoff : ∑ j ∈ Finset.univ.erase i,
          ∫ y, (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2 ∂(stdSimplexProb m) =
          (m : ℝ) * (4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) := by
        have hcongr : ∀ j ∈ Finset.univ.erase i,
            ∫ y, (baryCoords m y i) ^ 2 * (baryCoords m y j) ^ 2 ∂(stdSimplexProb m) =
              4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
          fun j hj => integral_baryCoords_sq_mul_sq_stdSimplexProb m
            (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hdiag, hoff]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    push_cast
    field_simp [hm1, hm2, hm3, hm4]
    ring
  rw [hS2]
  dsimp only [c]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hm2, hm3, hm4]
  ring

private lemma integral_baryCoords_mul_mul_simplexTestPoly {m : ℕ} (hm : 1 ≤ m)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    ∫ y, baryCoords m y i * baryCoords m y j * simplexTestPoly m y ∂(stdSimplexProb m) =
      4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  have heq : ∀ a b : Fin (m + 1), a ≠ b →
      ∫ y, baryCoords m y a * baryCoords m y b * simplexTestPoly m y ∂(stdSimplexProb m) =
        ∫ y, baryCoords m y i * baryCoords m y j * simplexTestPoly m y ∂(stdSimplexProb m) := by
    intro a b hab
    let σ₁ := Equiv.swap i a
    let σ₂ := Equiv.swap (σ₁ j) b
    let σ : Equiv.Perm (Fin (m + 1)) := σ₁.trans σ₂
    have hσi : σ i = a := by
      dsimp only [σ, σ₁, σ₂]
      rw [Equiv.trans_apply, Equiv.swap_apply_left]
      have hne1 : a ≠ Equiv.swap i a j := fun h =>
        hij ((Equiv.swap i a).injective ((Equiv.swap_apply_left i a).trans h))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hab
    have hσj : σ j = b := by
      dsimp only [σ, σ₁, σ₂]
      rw [Equiv.trans_apply, Equiv.swap_apply_left]
    have h := integral_comp_baryPerm σ
      (f := fun y => baryCoords m y i * baryCoords m y j * simplexTestPoly m y)
      (((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul
        (continuous_simplexTestPoly m))
    have hpt : ∀ y,
        baryCoords m (baryPerm m σ y) i * baryCoords m (baryPerm m σ y) j *
            simplexTestPoly m (baryPerm m σ y) =
          baryCoords m y a * baryCoords m y b * simplexTestPoly m y := fun y => by
      rw [baryCoords_baryPerm, baryCoords_baryPerm, simplexTestPoly_baryPerm, hσi, hσj]
    simp_rw [hpt] at h
    exact h
  set I := ∫ y, baryCoords m y i * baryCoords m y j * simplexTestPoly m y ∂(stdSimplexProb m)
  have hsum : ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
      ∫ y, baryCoords m y a * baryCoords m y b * simplexTestPoly m y ∂(stdSimplexProb m) =
      ∫ y, (simplexTestPoly m y) ^ 2 ∂(stdSimplexProb m) := by
    have hinner_int : ∀ a : Fin (m + 1),
        ∑ b ∈ Finset.univ.erase a,
          ∫ y, baryCoords m y a * baryCoords m y b * simplexTestPoly m y ∂(stdSimplexProb m) =
        ∫ y, (∑ b ∈ Finset.univ.erase a, baryCoords m y a * baryCoords m y b *
          simplexTestPoly m y) ∂(stdSimplexProb m) := fun a =>
      (integral_finsetSum _ fun b _ => integrable_stdSimplexProb_of_continuous
        (f := fun y => baryCoords m y a * baryCoords m y b * simplexTestPoly m y)
        (((continuous_baryCoords m a).mul (continuous_baryCoords m b)).mul
          (continuous_simplexTestPoly m))).symm
    simp_rw [hinner_int]
    rw [← integral_finsetSum _ fun a _ => integrable_stdSimplexProb_of_continuous
      (f := fun y => ∑ b ∈ Finset.univ.erase a,
        baryCoords m y a * baryCoords m y b * simplexTestPoly m y)
      (continuous_finsetSum _ fun b _ =>
        ((continuous_baryCoords m a).mul (continuous_baryCoords m b)).mul
          (continuous_simplexTestPoly m))]
    have hpt : ∀ y : Fin m → ℝ,
        ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
            baryCoords m y a * baryCoords m y b * simplexTestPoly m y =
          ((m : ℝ) / ((m : ℝ) + 2)) * simplexTestPoly m y + (simplexTestPoly m y) ^ 2 := by
      intro y
      have h1 : ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
            baryCoords m y a * baryCoords m y b =
          1 - ∑ a : Fin (m + 1), (baryCoords m y a) ^ 2 := by
        have hall : ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), baryCoords m y a * baryCoords m y b =
            1 := by
          rw [← Finset.sum_mul_sum, sum_baryCoords, one_mul]
        have hsplit : ∀ a : Fin (m + 1),
            ∑ b : Fin (m + 1), baryCoords m y a * baryCoords m y b =
              (baryCoords m y a) ^ 2 +
                ∑ b ∈ Finset.univ.erase a, baryCoords m y a * baryCoords m y b := fun a => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sq]
        simp_rw [hsplit, Finset.sum_add_distrib] at hall
        linarith
      calc
        ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
            baryCoords m y a * baryCoords m y b * simplexTestPoly m y
          = (∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
              baryCoords m y a * baryCoords m y b) * simplexTestPoly m y := by
            simp_rw [← Finset.sum_mul]
        _ = (1 - ∑ a : Fin (m + 1), (baryCoords m y a) ^ 2) * simplexTestPoly m y := by rw [h1]
        _ = ((m : ℝ) / ((m : ℝ) + 2) + simplexTestPoly m y) * simplexTestPoly m y := by
            congr 1; unfold simplexTestPoly
            have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hm2]; ring
        _ = ((m : ℝ) / ((m : ℝ) + 2)) * simplexTestPoly m y + (simplexTestPoly m y) ^ 2 := by
            ring
    simp_rw [hpt]
    rw [integral_add
        (integrable_stdSimplexProb_of_continuous
          (f := fun y => ((m : ℝ) / ((m : ℝ) + 2)) * simplexTestPoly m y)
          (continuous_const.mul (continuous_simplexTestPoly m)))
        (integrable_stdSimplexProb_of_continuous
          (f := fun y => (simplexTestPoly m y) ^ 2) ((continuous_simplexTestPoly m).pow 2)),
      integral_const_mul, integral_simplexTestPoly_eq_zero, mul_zero, zero_add]
  have hcnt : ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
      ∫ y, baryCoords m y a * baryCoords m y b * simplexTestPoly m y ∂(stdSimplexProb m) =
      (((m : ℝ) + 1) * (m : ℝ)) * I := by
    have h1 : ∀ a : Fin (m + 1),
        ∑ b ∈ Finset.univ.erase a,
          ∫ y, baryCoords m y a * baryCoords m y b * simplexTestPoly m y ∂(stdSimplexProb m) =
        (m : ℝ) * I := fun a => by
      rw [Finset.sum_congr rfl fun b hb => heq a b (Finset.ne_of_mem_erase hb).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hcnt, integral_simplexTestPoly_sq] at hsum
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero hm1 hm0)
  rw [hsum]
  field_simp [hm0, hm1, hm2, hm3, hm4]

/-- **Explicit L¹ Quadratic-Gap Transfer Certificate (Barycentric Form):**
For `m ≥ 1`, any simplex vertices `v : Fin (m + 1) → E`, and any affine function
`x ↦ ⟪a, x⟫ + c`:
$$\frac{4}{(m + 2)(m + 3)(m + 4)} \mathbb{E}[W_v(\Lambda)]
  \le \mathbb{E}\bigl[|\langle a, \Sigma \Lambda_i v_i\rangle + c
    - \|\Sigma \Lambda_i v_i\|^2|\bigr].$$ -/
theorem four_div_mul_integral_simplexQuadGap_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → E) (a : E) (c : ℝ) :
    (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
        ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) ≤
      ∫ y, |⟪a, simplexBaryMap v y⟫ + c - ‖simplexBaryMap v y‖ ^ 2| ∂(stdSimplexProb m) := by
  let f : (Fin m → ℝ) → ℝ := fun y => ⟪a, simplexBaryMap v y⟫ + c - ‖simplexBaryMap v y‖ ^ 2
  have hf_cont : Continuous f :=
    ((continuous_const.inner (continuous_simplexBaryMap v)).add continuous_const).sub
      ((continuous_simplexBaryMap v).norm.pow 2)
  have hle : ∫ y, f y * simplexTestPoly m y ∂(stdSimplexProb m) ≤
      ∫ y, |f y| ∂(stdSimplexProb m) := by
    refine integral_mono_ae
      (integrable_stdSimplexProb_of_continuous (f := fun y => f y * simplexTestPoly m y)
        (hf_cont.mul (continuous_simplexTestPoly m)))
      (integrable_stdSimplexProb_of_continuous (f := fun y => |f y|) hf_cont.abs) ?_
    filter_upwards [stdSimplexProb_ae_mem_solidSimplex m] with y hy
    calc
      f y * simplexTestPoly m y ≤ |f y * simplexTestPoly m y| := le_abs_self _
      _ = |f y| * |simplexTestPoly m y| := abs_mul _ _
      _ ≤ |f y| * 1 := mul_le_mul_of_nonneg_left (abs_simplexTestPoly_le_one hy) (abs_nonneg _)
      _ = |f y| := mul_one _
  let α : Fin (m + 1) → ℝ := fun i => ⟪a, v i⟫ + c - ‖v i‖ ^ 2
  have hf_decomp : ∀ y : Fin m → ℝ,
      f y = (∑ i : Fin (m + 1), baryCoords m y i * α i) +
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          baryCoords m y i * baryCoords m y j * ‖v i - v j‖ ^ 2 := fun y => by
    have hlin : ⟪a, simplexBaryMap v y⟫ + c =
        ∑ i : Fin (m + 1), baryCoords m y i * (⟪a, v i⟫ + c) := by
      rw [simplexBaryMap, inner_sum]
      have hc : c = ∑ i : Fin (m + 1), baryCoords m y i * c := by
        rw [← Finset.sum_mul, sum_baryCoords, one_mul]
      conv_lhs => rw [hc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]; ring
    have hgap := simplexQuadGap_eq_half_sum_sq v (sum_baryCoords m y)
    unfold simplexQuadGap at hgap
    dsimp only [f, α]
    rw [hlin, ← hgap]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change _ = _ + (_ - ‖simplexBaryMap v y‖ ^ 2)
    ring
  have hcalc : ∫ y, f y * simplexTestPoly m y ∂(stdSimplexProb m) =
      (4 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
        ∫ y, simplexQuadGap v (baryCoords m y) ∂(stdSimplexProb m) := by
    have hpt : ∀ y, f y * simplexTestPoly m y =
        (∑ i : Fin (m + 1), α i * (baryCoords m y i * simplexTestPoly m y)) +
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ‖v i - v j‖ ^ 2 * (baryCoords m y i * baryCoords m y j * simplexTestPoly m y) := by
      intro y
      rw [hf_decomp y, add_mul, Finset.sum_mul, mul_assoc, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [integral_add
        (integrable_stdSimplexProb_of_continuous
          (f := fun y => ∑ i : Fin (m + 1), α i * (baryCoords m y i * simplexTestPoly m y))
          (continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_baryCoords m i).mul (continuous_simplexTestPoly m))))
        (integrable_stdSimplexProb_of_continuous
          (f := fun y => (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            ‖v i - v j‖ ^ 2 * (baryCoords m y i * baryCoords m y j * simplexTestPoly m y))
          (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            continuous_finsetSum _ fun j _ => continuous_const.mul
              (((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul
                (continuous_simplexTestPoly m)))))]
    have hlin0 : ∫ y, (∑ i : Fin (m + 1), α i * (baryCoords m y i * simplexTestPoly m y))
        ∂(stdSimplexProb m) = 0 := by
      rw [integral_finsetSum _ fun i _ => integrable_stdSimplexProb_of_continuous
        (f := fun y => α i * (baryCoords m y i * simplexTestPoly m y))
        (continuous_const.mul ((continuous_baryCoords m i).mul (continuous_simplexTestPoly m)))]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, integral_baryCoords_mul_simplexTestPoly_eq_zero, mul_zero]
    rw [hlin0, zero_add, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_stdSimplexProb_of_continuous
        (f := fun y => ∑ j : Fin (m + 1),
          ‖v i - v j‖ ^ 2 * (baryCoords m y i * baryCoords m y j * simplexTestPoly m y))
        (continuous_finsetSum _ fun j _ => continuous_const.mul
          (((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul
            (continuous_simplexTestPoly m)))]
    have hquad : ∀ i : Fin (m + 1),
        ∫ y, (∑ j : Fin (m + 1),
            ‖v i - v j‖ ^ 2 * (baryCoords m y i * baryCoords m y j * simplexTestPoly m y))
            ∂(stdSimplexProb m) =
          (4 / (((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3) * ((m : ℝ) + 4))) *
            ∑ j : Fin (m + 1), ‖v i - v j‖ ^ 2 := fun i => by
      rw [integral_finsetSum _ fun j _ => integrable_stdSimplexProb_of_continuous
        (f := fun y =>
          ‖v i - v j‖ ^ 2 * (baryCoords m y i * baryCoords m y j * simplexTestPoly m y))
        (continuous_const.mul (((continuous_baryCoords m i).mul (continuous_baryCoords m j)).mul
          (continuous_simplexTestPoly m))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      by_cases hij : i = j
      · subst hij; simp
      · rw [integral_baryCoords_mul_mul_simplexTestPoly hm hij]; ring
    simp_rw [hquad, ← Finset.mul_sum, integral_simplexQuadGap_stdSimplexProb]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hm1, hm2, hm3, hm4]
  rw [← hcalc]
  exact hle

/-- **Explicit L¹ Quadratic-Gap Transfer Certificate on a Simplex in `E`:**
for any nondegenerate simplex `conv σ ⊆ E` (with `m = finrank ℝ E ≥ 1`) and any function `h`
agreeing with an affine function on `conv σ`:
$$\frac{4}{(m + 2)(m + 3)(m + 4)} \int_{\operatorname{conv}\sigma} W_\sigma(x)\,dx
  \le \int_{\operatorname{conv}\sigma} |h(x) - \|x\|^2|\,dx.$$ -/
theorem four_div_mul_setIntegral_interpGap_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hm : 1 ≤ Module.finrank ℝ E) {σ : Finset E} (hcard : σ.card = Module.finrank ℝ E + 1)
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) {h : E → ℝ} {a : E} {c : ℝ}
    (hh : ∀ x ∈ convexHull ℝ (σ : Set E), h x = ⟪a, x⟫ + c) :
    (4 / (((Module.finrank ℝ E : ℝ) + 2) * ((Module.finrank ℝ E : ℝ) + 3) *
        ((Module.finrank ℝ E : ℝ) + 4))) *
        ∫ x in convexHull ℝ (σ : Set E), interpGap σ x ≤
      ∫ x in convexHull ℝ (σ : Set E), |h x - ‖x‖ ^ 2| := by
  set m := Module.finrank ℝ E
  set v : Fin (m + 1) → E := fun i => (simplexEnum σ hcard i : E)
  have hrange : range v = (σ : Set E) := range_simplexEnum σ hcard
  have hv_ind : AffineIndependent ℝ v := affineIndependent_simplexEnum hcard hσ
  have hch_eq : convexHull ℝ (σ : Set E) = convexHull ℝ (range v) := by rw [hrange]
  have hset_int : ∀ f : E → ℝ,
      ∫ x in convexHull ℝ (range v), f x =
        volume.real (convexHull ℝ (range v)) *
          ∫ y, f (simplexBaryMap v y) ∂(stdSimplexProb m) := fun f => by
    have havg := setAverage_convexHull_simplex_eq_integral_stdSimplexProb (volume : Measure E)
      rfl hv_ind f
    rw [setAverage_eq, smul_eq_mul] at havg
    by_cases h0 : volume.real (convexHull ℝ (range v)) = 0
    · have hnull : volume (convexHull ℝ (range v)) = 0 := by
        rwa [measureReal_eq_zero_iff
          (((finite_range v).isCompact_convexHull ℝ).measure_lt_top).ne] at h0
      rw [h0, zero_mul, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    · rw [← havg, mul_inv_cancel_left₀ h0]
  have hcongr : ∫ x in convexHull ℝ (σ : Set E), |h x - ‖x‖ ^ 2| =
      ∫ x in convexHull ℝ (σ : Set E), |⟪a, x⟫ + c - ‖x‖ ^ 2| :=
    setIntegral_congr_fun (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
      fun x hx => by rw [hh x hx]
  have hgap : ∀ y : Fin m → ℝ, interpGap σ (simplexBaryMap v y) =
      simplexQuadGap v (baryCoords m y) := interpGap_simplexBaryMap rfl hcard hσ
  rw [hcongr, hch_eq, hset_int, hset_int]
  simp_rw [hgap]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (four_div_mul_integral_simplexQuadGap_le hm v a c)
    measureReal_nonneg

end SimplexL1Transfer

end

end ConvexGeom
