/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

import ConvexGeom.Polytope

/-! Checks for `ConvexGeom.Polytope`. -/

namespace ConvexGeomChecks

open ConvexGeom MeasureTheory Set
open scoped ENNReal

/-- Dimension 1 simplex `[0, 3]` in `ℝ` has Lebesgue volume `3`. -/
example :
    volume (convexHull ℝ (Set.range ![(0 : ℝ), 3])) = ENNReal.ofReal 3 := by
  have hrange : Set.range ![(0 : ℝ), 3] = {(0 : ℝ), 3} := by
    ext x
    simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hrange, convexHull_pair, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 3), Real.volume_Icc]
  norm_num

/-- Dimension 2 standard triangle `(0, 0), (1, 0), (0, 1)` in `EuclideanSpace ℝ (Fin 2)`
has volume `1 / 2` , computed via the public `volume_convexHull_simplex_euclideanSpace_matrix` API.
-/
example :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    volume (convexHull ℝ (Set.range v)) = ENNReal.ofReal (1 / 2 : ℝ) := by
  intro v
  rw [volume_convexHull_simplex_euclideanSpace_matrix v]
  have hdet : (simplexEdgeMatrix (fun i => (v i).ofLp)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [simplexEdgeMatrix_apply, v]
  rw [hdet, abs_one, Nat.factorial_two]
  norm_num

/-- Degenerate simplex with a repeated vertex has volume `0`. -/
example :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 0]]
    volume (convexHull ℝ (Set.range v)) = 0 := by
  intro v
  rw [volume_convexHull_simplex_euclideanSpace_matrix v]
  have hdet : (simplexEdgeMatrix (fun i => (v i).ofLp)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [simplexEdgeMatrix_apply, v]
  rw [hdet, abs_zero, zero_div, ENNReal.ofReal_zero]

/-- General position in dimension 0: a singleton family in `EuclideanSpace ℝ (Fin 0)` is
vacuously in general position. -/
example : InGeneralPosition (fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 0))) := by
  intro s hs
  have hcard : s.card ≤ 1 := by
    simpa [finrank_euclideanSpace_fin] using hs
  have : Subsingleton (s : Set (Fin 1)) :=
    ⟨fun a b => Subtype.ext (Finset.card_le_one.mp hcard a.val a.property b.val b.property)⟩
  exact affineIndependent_of_subsingleton ℝ _

/-- General position in dimension 1: two distinct points `0, 1 ∈ ℝ` are in general position. -/
example : InGeneralPosition ![(0 : ℝ), 1] := by
  intro s hs
  by_cases h2 : s.card ≤ 1
  · have : Subsingleton (s : Set (Fin 2)) :=
      ⟨fun a b => Subtype.ext (Finset.card_le_one.mp h2 a.val a.property b.val b.property)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have hfull : s = Finset.univ := by
      have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
      have hfin : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      have heq : s.card = 2 := by omega
      exact Finset.eq_univ_of_card s (by simpa [hfin] using heq)
    subst hfull
    unfold AffineIndepOn
    let i0 : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := ⟨(0 : Fin 2), Finset.mem_univ _⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ i0]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi1 : i.val = ⟨(1 : Fin 2), Finset.mem_univ _⟩ := by
      rcases i with ⟨⟨j, hj⟩, hne⟩
      fin_cases j
      · exact absurd (Subtype.ext rfl) hne
      · rfl
    have hsum : ∑ x : {x : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) // x ≠ i0},
        g x • ((![(0 : ℝ), 1] x.val.val) -ᵥ (![(0 : ℝ), 1] i0.val)) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [hi1, i0]
      · intro b _ hbi
        exfalso
        apply hbi
        ext
        rcases b with ⟨⟨j, _⟩, hne⟩
        fin_cases j
        · exact absurd (Subtype.ext rfl) hne
        · simp [hi1]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hsum] at hg

/-- Three collinear points `(0, 0), (1, 0), (2, 0)` in `ℝ²` are NOT in general position. -/
example :
    ¬ InGeneralPosition
      (![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]] :
        Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
  intro hgp
  have hind_on := hgp Finset.univ (by simp)
  let emb : Fin 3 ↪ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
    ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun _ _ h => congrArg Subtype.val h⟩
  have hind : AffineIndependent ℝ
      (![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]] :
        Fin 3 → EuclideanSpace ℝ (Fin 2)) := hind_on.comp_embedding emb
  rw [affineIndependent_iff] at hind
  let w : Fin 3 → ℝ := ![1, -2, 1]
  have hw_sum : Finset.univ.sum w = 0 := by
    simp [w, Fin.sum_univ_three]
    norm_num
  have hw_vsum :
      ∑ e : Fin 3, w e •
        (![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]] :
          Fin 3 → EuclideanSpace ℝ (Fin 2)) e = 0 := by
    ext k
    fin_cases k <;> simp [w, Fin.sum_univ_three]
  have hzero := hind Finset.univ w hw_sum hw_vsum 0 (Finset.mem_univ 0)
  simp [w] at hzero

/-- Exact first and second barycentric moments on the standard 2-simplex. -/
example :
    (∫ x, baryCoords 2 x 0 ∂stdSimplexProb 2 = 1 / 3) ∧
      (∫ x, baryCoords 2 x 0 ^ 2 ∂stdSimplexProb 2 = 1 / 6) := by
  refine ⟨?_, ?_⟩
  · rw [integral_baryCoords_stdSimplexProb]; norm_num
  · rw [integral_baryCoords_sq_stdSimplexProb]; norm_num

/-- Simplex covariance-trace isoperimetric bound (`SimplexAnalysis`). -/
example {d : ℕ} (hd : 1 ≤ d) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * (((d.factorial : ℝ) ^ (2 / (d : ℝ))) / ((d : ℝ) + 1) ^ (1 / (d : ℝ))) *
        (volume.real (convexHull ℝ (Set.range v))) ^ (2 / (d : ℝ)) ≤
      ∑ i : Fin (d + 1),
        ‖v i - (1 / ((d : ℝ) + 1)) • ∑ j : Fin (d + 1), v j‖ ^ 2 :=
  simplex_vertex_variance_ge_volume_rpow hd v

/-- Half-ball origin separation and Minkowski–Weyl `H → V` duality (`Polyhedral`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∉ interior K) {R : ℝ} :
    volume (Metric.closedBall (0 : E) R) ≤ 2 * volume (Metric.closedBall (0 : E) R \ K) :=
  volume_closedBall_sdiff_ge_half_of_zero_notMem_interior hK h0

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Finset (E × ℝ)} (hb : Bornology.IsBounded (hPolyhedron H)) :
    ∃ V : Finset E, hPolyhedron H = convexHull ℝ (V : Set E) ∧
      (V : Set E) = (hPolyhedron H).extremePoints ℝ :=
  exists_finset_convexHull_eq_hPolyhedron hb

/-- Pulling triangulation union and Lebesgue volume additivity (`Triangulation`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {rank : E → ℕ} {V : Finset E} (hV : V.Nonempty)
    (hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = Module.finrank ℝ E)
    (hinj : Set.InjOn rank (polytopeVertices V : Set E)) :
    (⋃ σ ∈ pullTriang rank V, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E) ∧
      volume (convexHull ℝ (V : Set E)) =
        ∑ σ ∈ pullTriang rank V, volume (convexHull ℝ (σ : Set E)) :=
  ⟨pullTriang_iUnion_eq hinj, volume_convexHull_eq_sum_pullTriang hV hfull hinj⟩

/-- Conforming simplicial triangulation of Laguerre cells (`Laguerre`). -/
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι]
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
        ∀ x ∈ convexHull ℝ (σ : Set E), piecewiseAffineMax p b x = inner ℝ (p i) x + b i) :=
  exists_conforming_triangulation_piecewiseAffineMax hb p b

/-- Halfspace polyhedron basics (`HPolyhedron`) and conforming triangulation disjointness
(`Triangulation`). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Finset (E × ℝ)) :
    Convex ℝ (hPolyhedron H) ∧ IsClosed (hPolyhedron H) :=
  ⟨convex_hPolyhedron H, isClosed_hPolyhedron H⟩

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : Finset (Finset E)}
    (hind : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E))
    (hinter : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) :
    (T : Set (Finset E)).Pairwise
      (Function.onFun (AEDisjoint (volume : Measure E))
        (fun σ : Finset E => convexHull ℝ (σ : Set E))) :=
  pairwise_aedisjoint_of_conforming hind hinter

/-- The uniform law on a simplex is the pushforward of `stdSimplexProb` under `simplexBaryMap`. -/
example {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v) :
    (stdSimplexProb d).map (simplexBaryMap v) =
      (volume (convexHull ℝ (Set.range v)))⁻¹ • volume.restrict (convexHull ℝ (Set.range v)) :=
  map_simplexBaryMap_stdSimplexProb volume (finrank_euclideanSpace_fin) hv

/-- Local Gruber (`delErr`) and Ludwig (`ldelErr`) paraboloid approximation limits and positivity
of `ldelConst`. -/
example {m : ℕ} (hm : 1 ≤ m) :
    (∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N)
        Filter.atTop (nhds (ENNReal.ofReal L))) ∧
    (∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N)
        Filter.atTop (nhds (ENNReal.ofReal L))) ∧
    0 < ldelConst m :=
  ⟨tendsto_delErr hm, tendsto_ldelErr hm, ldelConst_pos hm⟩

/-- Ludwig's asymptotic polytopal approximation theorem for the Euclidean unit ball. -/
example {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        bestVertexErr (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N)
      Filter.atTop
      (nhds (ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
          (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  tendsto_bestVertexErr_closedBall hd

end ConvexGeomChecks
