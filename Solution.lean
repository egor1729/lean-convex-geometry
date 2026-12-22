/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom

import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

/-!
# Comparator Proofs (`Solution`)

Connects the 82 Mathlib-only statements in `Challenge.lean` to their completed proofs in
`ConvexGeom`. Run `./scripts/verify-comparator.sh` (or `lake comparator --paranoid`) to verify that
every declaration matches `Challenge.lean` identically, uses only `{propext, Quot.sound,
Classical.choice}`, and is accepted by Lean's kernel and the bundled independent checkers.
-/

namespace ConvexGeomChallenge

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Auxiliary Definitions (Identical to `Challenge.lean`) -/

@[expose]
noncomputable def minkowskiSurfaceArea {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Set E) : ℝ≥0∞ :=
  Filter.liminf
    (fun t : ℝ => (volume (K + t • Metric.closedBall (0 : E) 1) - volume K) / ENNReal.ofReal t)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))

@[expose]
noncomputable def sphereProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

@[expose]
noncomputable def meanWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) : ℝ :=
  ∫ u : Metric.sphere (0 : E) 1,
    sSup ((fun x : E => ⟪x, u.val⟫) '' (K : Set E)) ∂(sphereProb (E := E))

@[expose]
noncomputable def powerMean (p : EReal) (t : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else if p = ⊥ then min a b
  else if p = ⊤ then max a b
  else if p.toReal = 0 then a ^ (1 - t) * b ^ t
  else (ENNReal.ofReal (1 - t) * a ^ p.toReal + ENNReal.ofReal t * b ^ p.toReal) ^ p.toReal⁻¹

@[expose]
noncomputable def delErr (m N : ℕ) : ℝ≥0∞ := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  exact ⨅ (T : Finset (Finset (EuclideanSpace ℝ (Fin m))))
    (_ : (∀ σ ∈ T, σ.card = m + 1) ∧
         (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin m))) ∧
         (⋃ σ ∈ T, convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))) = Q ∧
         (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
           convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin m))) =
           convexHull ℝ ((σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
             (σ₂ : Set (EuclideanSpace ℝ (Fin m))))))
    (_ : (T.biUnion id).card ≤ N),
    ENNReal.ofReal (∫ x in Q,
      if h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m))) then
        if hnd : AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
            affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤ then
          ∑ v : h.choose,
            ((⟨(↑), hnd.1, hnd.2⟩ :
              AffineBasis h.choose ℝ (EuclideanSpace ℝ (Fin m))).coord v x) *
              ‖(v : EuclideanSpace ℝ (Fin m))‖ ^ 2 - ‖x‖ ^ 2
        else 0
      else 0)

@[expose]
noncomputable def ldelErr (m N : ℕ) : ℝ≥0∞ :=
  let Q : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  ⨅ (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (b : Fin (n + 1) → ℝ)
    (_ : (⋃ i : Fin (n + 1),
      (Q ∩ {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ).ncard ≤ N),
    ENNReal.ofReal (∫ x in Q,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪p i, x⟫ + b i) - ‖x‖ ^ 2|)

@[expose]
noncomputable def ldelConst (m : ℕ) : ℝ :=
  (Filter.limUnder Filter.atTop fun N : ℕ =>
    (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N).toReal

@[expose]
def IsLogConcaveMeasure {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → ∀ {t : ℝ}, 0 < t → t < 1 →
    μ A ^ (1 - t) * μ B ^ t ≤ μ ((1 - t) • A + t • B)

/-! ### Private Bridge Lemmas -/

private lemma delErr_eq (m N : ℕ) : delErr m N = ConvexGeom.delErr m N := by
  classical
  unfold delErr ConvexGeom.delErr
  refine iInf_congr fun T => ?_
  have hiff : ((∀ σ ∈ T, σ.card = m + 1) ∧
      (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → EuclideanSpace ℝ (Fin m))) ∧
      (⋃ σ ∈ T, convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))) =
        {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ∧
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
        convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
          convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin m))) =
        convexHull ℝ ((σ₁ : Set (EuclideanSpace ℝ (Fin m))) ∩
          (σ₂ : Set (EuclideanSpace ℝ (Fin m)))))) ↔
      ConvexGeom.IsConformingTriangulation (ConvexGeom.unitCube m) T := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun σ hσ => by rw [finrank_euclideanSpace_fin]; exact h1 σ hσ, h2, h3, h4⟩
    · intro hT
      exact ⟨fun σ hσ => by simpa [finrank_euclideanSpace_fin] using hT.card_eq σ hσ,
        hT.affineIndependent, hT.iUnion_eq, hT.inter_eq⟩
  have hcard : (T.biUnion id).card = (ConvexGeom.triangVertices T).card := by
    congr 1; ext x; simp [ConvexGeom.mem_triangVertices]
  have hgap : ∀ x : EuclideanSpace ℝ (Fin m),
      (if h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m))) then
        if hnd : AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
            affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤ then
          ∑ v : h.choose,
            ((⟨(↑), hnd.1, hnd.2⟩ :
              AffineBasis h.choose ℝ (EuclideanSpace ℝ (Fin m))).coord v x) *
              ‖(v : EuclideanSpace ℝ (Fin m))‖ ^ 2 - ‖x‖ ^ 2
        else 0
      else 0) = ConvexGeom.triangInterpGap T x := fun x => by
    unfold ConvexGeom.triangInterpGap ConvexGeom.interpGap
    by_cases h : ∃ σ ∈ T, x ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin m)))
    · simp only [h, ↓reduceDIte]
      by_cases hnd : ConvexGeom.IsNondegSimplex h.choose
      · have hnd' : AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
            affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤ := hnd
        simp only [hnd, hnd', ↓reduceDIte]
        rfl
      · have hnd' : ¬(AffineIndependent ℝ ((↑) : h.choose → EuclideanSpace ℝ (Fin m)) ∧
            affineSpan ℝ (Set.range ((↑) : h.choose → EuclideanSpace ℝ (Fin m))) = ⊤) := hnd
        simp only [hnd, hnd', ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
  simp_rw [hiff, hcard, hgap]
  rfl

private lemma ldelErr_eq (m N : ℕ) : ldelErr m N = ConvexGeom.ldelErr m N := by
  classical
  unfold ldelErr ConvexGeom.ldelErr
  refine iInf_congr fun n => iInf_congr fun p => iInf_congr fun b => ?_
  have hset : (⋃ i : Fin (n + 1),
      ({x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ∩
        {x | ∀ j, ⟪p j, x⟫ + b j ≤ ⟪p i, x⟫ + b i}).extremePoints ℝ) =
      (ConvexGeom.laguerreVertices (ConvexGeom.cubeHalfspaces m) p b :
        Set (EuclideanSpace ℝ (Fin m))) := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, ConvexGeom.mem_laguerreVertices,
      ConvexGeom.mem_clippedLaguerreVertices, ConvexGeom.hPolyhedron_cubeHalfspaces]
    rfl
  rw [hset, Set.ncard_coe_finset]
  rfl

private lemma ldelConst_eq (m : ℕ) : ldelConst m = ConvexGeom.ldelConst m := by
  unfold ldelConst ConvexGeom.ldelConst
  simp_rw [ldelErr_eq]

private lemma mahlerVolumeAt_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Set E) (z : E) :
    volume K * volume {y : E | ∀ x ∈ K, ⟪x - z, y⟫ ≤ 1} =
      ConvexGeom.mahlerVolumeAt (volume : Measure E) K z := by
  have hvol_eq : volume ((fun x : E => x - z) '' K) = volume K := by
    have hpre : (fun x : E => x - z) '' K = (fun x : E => z + x) ⁻¹' K := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy]; simpa [add_sub_cancel] using hx,
        fun hy => ⟨z + y, hy, by abel⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hpol_eq : ConvexGeom.polarBody ((fun x : E => x - z) '' K) =
      {y : E | ∀ x ∈ K, ⟪x - z, y⟫ ≤ 1} := by
    ext y
    simp [ConvexGeom.polarBody]
  unfold ConvexGeom.mahlerVolumeAt ConvexGeom.mahlerVolume
  rw [hvol_eq, hpol_eq]

private lemma orthoSlice_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) {u : E} (hu : ‖u‖ = 1) (c : E) (t : ℝ) :
    {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + t • u + (w : E) ∈ K} =
      ConvexGeom.slice (ConvexGeom.orthoSplitProd hu '' (-c +ᵥ K)) t := by
  ext w
  simp only [Set.mem_ofPred_eq, ConvexGeom.slice, Set.mem_image]
  constructor
  · intro hw
    refine ⟨t • u + (w : E), ⟨c + t • u + (w : E), hw, by simp [add_assoc]⟩, ?_⟩
    rw [← ConvexGeom.orthoSplitProd_symm_apply hu (t, w), LinearEquiv.apply_symm_apply]
  · rintro ⟨x, ⟨y, hy, rfl⟩, hxy⟩
    have hx := congrArg (ConvexGeom.orthoSplitProd hu).symm hxy
    rw [LinearEquiv.symm_apply_apply, ConvexGeom.orthoSplitProd_symm_apply] at hx
    have hy' : c + t • u + (w : E) = y := by
      have hneg : -c + y = t • u + (w : E) := hx
      calc
        c + t • u + (w : E) = c + (t • u + (w : E)) := by abel
        _ = c + (-c + y) := by rw [← hneg]
        _ = y := by abel
    rwa [hy']

private lemma mk_john_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x) :
    ConvexGeom.IsJohnDecomposition u c := by
  refine ⟨hu, hc, ?_⟩
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ConvexGeom.rankOne_apply, smul_smul,
    LinearMap.id_coe, id_eq]
  simpa [real_inner_comm] using hid x

/-! ### 1. Metric & Duality -/

theorem blaschke_selection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) (K : ℕ → ConvexBody E)
    (hK : ∀ n, (K n : Set E) ⊆ C) :
    ∃ K₀ : ConvexBody E, (K₀ : Set E) ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (K ∘ φ) Filter.atTop (nhds K₀) :=
  ConvexGeom.blaschke_selection hC K hK

theorem bipolar_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hconv : Convex ℝ K) (hclosed : IsClosed K) (h0 : (0 : E) ∈ K) :
    {z : E | ∀ y ∈ {w : E | ∀ x ∈ K, ⟪x, w⟫ ≤ 1}, ⟪y, z⟫ ≤ 1} = K :=
  ConvexGeom.polarBody_polarBody hconv hclosed h0

theorem supporting_hyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) {y : E} (hy : y ∈ frontier (K : Set E)) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ (K : Set E), ⟪x, u⟫ ≤ ⟪y, u⟫ := by
  obtain ⟨u, hu, hnorm⟩ := ConvexGeom.exists_supporting_normal_of_mem_frontier K hy
  refine ⟨u, hu, fun x hx => ?_⟩
  have hle : ⟪x - y, u⟫ ≤ 0 := hnorm x hx
  rw [inner_sub_left] at hle
  linarith

theorem hormander_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    dist K L ≤ r ↔
      ∀ u : E, ‖u‖ = 1 →
        |sSup ((fun x : E => ⟪x, u⟫) '' (K : Set E)) -
          sSup ((fun x : E => ⟪x, u⟫) '' (L : Set E))| ≤ r :=
  ConvexGeom.dist_le_iff_supportFn_sub_le_sphere hr

theorem minkowski_support_representation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : E → ℝ)
    (h_hom : ∀ c : ℝ, 0 ≤ c → ∀ u, h (c • u) = c * h u)
    (h_add : ∀ u v, h (u + v) ≤ h u + h v) :
    ∃! K : ConvexBody E, ∀ u : E, sSup ((fun x : E => ⟪x, u⟫) '' (K : Set E)) = h u := by
  obtain ⟨K, hK, huniq⟩ := ConvexGeom.exists_convexBody_supportFn_eq h h_hom h_add
  exact ⟨K, fun u => congrFun hK u, fun L hL => huniq L (funext hL)⟩

theorem steiner_point_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (Module.finrank ℝ E : ℝ) •
        ∫ u : Metric.sphere (0 : E) 1,
          sSup ((fun x : E => ⟪x, u.val⟫) '' (K : Set E)) • (u.val : E) ∂(sphereProb (E := E)) ∈
      (K : Set E) :=
  ConvexGeom.steinerPoint_mem K

theorem steiner_point_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K L : ConvexBody E) :
    let s (M : ConvexBody E) : E :=
      (Module.finrank ℝ E : ℝ) •
        ∫ u : Metric.sphere (0 : E) 1,
          sSup ((fun x : E => ⟪x, u.val⟫) '' (M : Set E)) • (u.val : E) ∂(sphereProb (E := E))
    dist (s K) (s L) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) * dist K L :=
  ConvexGeom.dist_steinerPoint_le K L

theorem fenchel_moreau {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x, f x ≠ ⊤)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (x₀ : E) :
    let conj (g : E → EReal) (y : E) : EReal := ⨆ x : E, ((⟪x, y⟫ : ℝ) : EReal) - g x
    conj (conj f) x₀ = f x₀ :=
  ConvexGeom.legendreTransform_legendreTransform ⟨hf_bot, hf_top⟩ hf_conv hf_lsc x₀

/-! ### 2. Polytopes, Combinatorial Convexity & Approximation -/

theorem simplex_volume {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal (|(Matrix.of fun i j : Fin d =>
        v j.succ i - v 0 i).det| / (d.factorial : ℝ)) :=
  ConvexGeom.volume_convexHull_simplex_matrix v

theorem radon_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : Fin (Module.finrank ℝ E + 2) → E) :
    ∃ I J : Finset (Fin (Module.finrank ℝ E + 2)),
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Finset.univ ∧
      (convexHull ℝ (v '' (I : Set _)) ∩ convexHull ℝ (v '' (J : Set _))).Nonempty :=
  ConvexGeom.radon_partition_fin v

theorem helly_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Finset (ConvexBody E))
    (hcard : Module.finrank ℝ E + 1 ≤ F.card)
    (hinter : ∀ G ⊆ F, G.card = Module.finrank ℝ E + 1 → (⋂ K ∈ G, (K : Set E)).Nonempty) :
    (⋂ K ∈ F, (K : Set E)).Nonempty :=
  ConvexGeom.helly_convexBody_finset F hcard hinter

theorem krein_milman_finDim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K :=
  ConvexGeom.convexHull_extremePoints_eq hKc hKconv

theorem straszewicz_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    K.extremePoints ℝ ⊆ closure (K.exposedPoints ℝ) :=
  ConvexGeom.extremePoints_subset_closure_exposedPoints hKc hKconv

theorem jung_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) :
    ∃ c : E, (K : Set E) ⊆ Metric.closedBall c
      (Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E + 1))) *
        Metric.diam (K : Set E)) :=
  ConvexGeom.jung_circumradius_convexBody K

theorem weyl_minkowski_halfspaces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Finset E} (h0 : (0 : E) ∈ interior (convexHull ℝ (S : Set E))) :
    ∃ U : Finset E, convexHull ℝ (S : Set E) = {x : E | ∀ u ∈ U, ⟪x, u⟫ ≤ 1} :=
  ⟨ConvexGeom.facetNormals S, ConvexGeom.weyl_minkowski_halfspaces h0⟩

theorem minkowski_weyl_h_to_v {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Finset (E × ℝ)}
    (hb : Bornology.IsBounded {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}) :
    ∃ V : Finset E,
      {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2} = convexHull ℝ (V : Set E) ∧
      (V : Set E) = {x : E | ∀ h ∈ H, ⟪x, h.1⟫ ≤ h.2}.extremePoints ℝ :=
  ConvexGeom.exists_finset_convexHull_eq_hPolyhedron hb

theorem polytope_conforming_triangulation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Finset E} (hV : V.Nonempty)
    (hfull : Module.finrank ℝ (vectorSpan ℝ (V : Set E)) = Module.finrank ℝ E) :
    ∃ T : Finset (Finset E),
      (∀ σ ∈ T, σ ⊆ V) ∧
      (∀ σ ∈ T, σ.card = Module.finrank ℝ E + 1) ∧
      (∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → E)) ∧
      (⋃ σ ∈ T, convexHull ℝ (σ : Set E)) = convexHull ℝ (V : Set E) ∧
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T,
        convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
          convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E))) ∧
      volume (convexHull ℝ (V : Set E)) =
        ∑ σ ∈ T, volume (convexHull ℝ (σ : Set E)) := by
  obtain ⟨rank, hinj⟩ := ConvexGeom.exists_injOn_rank (ConvexGeom.polytopeVertices V)
  refine ⟨ConvexGeom.pullTriang rank V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    exact (ConvexGeom.pullTriang_subset_vertices hinj hσ).trans
      (ConvexGeom.polytopeVertices_subset V)
  · intro σ hσ
    rw [← hfull]
    exact ConvexGeom.pullTriang_card hV hinj hσ
  · intro σ hσ
    exact ConvexGeom.pullTriang_affineIndependent hinj hσ
  · exact ConvexGeom.pullTriang_iUnion_eq hinj
  · intro σ₁ hσ₁ σ₂ hσ₂
    exact ConvexGeom.pullTriang_inter_eq hinj hσ₁ hσ₂
  · exact ConvexGeom.volume_convexHull_eq_sum_pullTriang hV hfull hinj

theorem simplex_covariance_trace_isoperimetry {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) * (((d.factorial : ℝ) ^ (2 / (d : ℝ))) / ((d : ℝ) + 1) ^ (1 / (d : ℝ))) *
        (volume.real (convexHull ℝ (Set.range v))) ^ (2 / (d : ℝ)) ≤
      ∑ i : Fin (d + 1),
        ‖v i - (1 / ((d : ℝ) + 1)) • ∑ j : Fin (d + 1), v j‖ ^ 2 :=
  ConvexGeom.simplex_vertex_variance_ge_volume_rpow hd v

theorem gruber_paraboloid_asymptotics {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * delErr m N)
        Filter.atTop (nhds (ENNReal.ofReal L)) := by
  simp_rw [delErr_eq]
  exact ConvexGeom.tendsto_delErr hm

theorem ludwig_paraboloid_asymptotics {m : ℕ} (hm : 1 ≤ m) :
    0 < ldelConst m ∧
      Filter.Tendsto (fun N : ℕ => (N : ℝ≥0∞) ^ ((2 : ℝ) / (m : ℝ)) * ldelErr m N)
        Filter.atTop (nhds (ENNReal.ofReal (ldelConst m))) := by
  obtain ⟨L, hL_nn, hL_tend⟩ := ConvexGeom.tendsto_ldelErr hm
  have hL_eq : ConvexGeom.ldelConst m = L := by
    rw [ConvexGeom.ldelConst, hL_tend.limUnder_eq, ENNReal.toReal_ofReal hL_nn]
  simp_rw [ldelConst_eq, ldelErr_eq]
  exact ⟨ConvexGeom.ldelConst_pos hm, hL_eq ▸ hL_tend⟩

theorem ludwig_ball_approximation {d : ℕ} (hd : 2 ≤ d) :
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    let err (N : ℕ) : ℝ :=
      sInf ((fun P : Set (EuclideanSpace ℝ (Fin d)) =>
        volume.real (symmDiff B P) / volume.real B) ''
        {P | ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
          V.Nonempty ∧ V.card ≤ N ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))})
    Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * err N)
      Filter.atTop
      (nhds (ldelConst (d - 1) / 2 *
        ((d : ℝ) * volume.real B) ^ (((d : ℝ) + 1) / ((d : ℝ) - 1)) /
        volume.real B)) := by
  intro B err
  rw [ldelConst_eq]
  exact ConvexGeom.tendsto_bestVertexErr_closedBall hd

/-! ### 3. Volume, Symmetrization & Isoperimetry -/

theorem prekopa_leindler {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z :=
  ConvexGeom.prekopa_leindler ht0 ht1 hf hg hh hcond

theorem borell_brascamp_lieb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : EReal} (hp : ((-(Module.finrank ℝ E : ℝ)⁻¹ : ℝ) : EReal) ≤ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hcond : ∀ x y : E, powerMean p t (f x) (g y) ≤ h ((1 - t) • x + t • y)) :
    let d := Module.finrank ℝ E
    let q : EReal :=
      if d = 0 then p
      else if p = ⊥ then ⊥
      else if p = ⊤ then (((d : ℝ)⁻¹ : ℝ) : EReal)
      else if 0 < 1 + (d : ℝ) * p.toReal then ((p.toReal / (1 + (d : ℝ) * p.toReal) : ℝ) : EReal)
      else ⊥
    powerMean q t (∫⁻ x : E, f x) (∫⁻ y : E, g y) ≤ ∫⁻ z : E, h z :=
  ConvexGeom.borell_brascamp_lieb hp ht0 ht1 hf hg hh hcond

theorem brunn_minkowski {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hAc : IsCompact A) (hAne : A.Nonempty)
    (hBc : IsCompact B) (hBne : B.Nonempty) :
    volume A ^ (1 / (Module.finrank ℝ E : ℝ)) + volume B ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      volume (A + B) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.brunn_minkowski_compact hAc hAne hBc hBne

theorem brunn_minkowski_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hA : Convex ℝ A) (hAc : IsCompact A) (hA0 : volume A ≠ 0)
    (hB : Convex ℝ B) (hBc : IsCompact B) (hB0 : volume B ≠ 0)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    volume.real (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        c * volume.real A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          d * volume.real B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ↔
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A :=
  ConvexGeom.volume_real_smul_add_smul_rpow_eq_iff hA hAc hA0 hB hBc hB0 hc hd

theorem brunn_concavity_principle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set (ℝ × E)} (hKconv : Convex ℝ K) (hKc : IsCompact K) :
    ConcaveOn ℝ {t : ℝ | {y : E | (t, y) ∈ K}.Nonempty}
      (fun t => (volume {y : E | (t, y) ∈ K}).toReal ^ (1 / (Module.finrank ℝ E : ℝ))) :=
  ConvexGeom.concaveOn_volume_slice_rpow hKconv hKc

theorem isodiametric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) :
    volume K ≤ volume (Metric.closedBall (0 : E) (Metric.diam K / 2)) :=
  ConvexGeom.isodiametric_inequality hKc

theorem rogers_shephard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKconv : Convex ℝ K) (hKc : IsCompact K) :
    volume (K - K) ≤ ((Nat.choose (2 * Module.finrank ℝ E) (Module.finrank ℝ E) : ℕ) : ℝ≥0∞) *
      volume K :=
  ConvexGeom.rogers_shephard hKconv hKc

theorem grunbaum_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (u : E) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) ^ Module.finrank ℝ E *
        volume.real (K : Set E) ≤
      volume.real {x ∈ (K : Set E) | 0 ≤ ⟪x - ⨍ y in (K : Set E), y ∂volume, u⟫} :=
  ConvexGeom.grunbaum_inequality K u

theorem graf_luschgy_quantization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (V : Finset E) (hV : V.Nonempty)
    (hi : IntegrableOn (fun x : E => V.inf' hV fun v => ‖x - v‖ ^ 2) A volume) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        (volume.real (Metric.closedBall (0 : E) 1)) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (V.card : ℝ) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        (volume.real A) ^ (1 + (2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      ∫ x in A, (V.inf' hV fun v => ‖x - v‖ ^ 2) :=
  ConvexGeom.setIntegral_inf_dist_sq_ge hAm hAfin V hV hi

theorem isoperimetric_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty) :
    (Module.finrank ℝ E : ℝ≥0∞) *
        volume K ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
        volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      minkowskiSurfaceArea K :=
  ConvexGeom.isoperimetric_inequality hKc hKne

theorem isoperimetric_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    minkowskiSurfaceArea (K : Set E) =
        (Module.finrank ℝ E : ℝ≥0∞) *
          volume (K : Set E) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) *
          volume (Metric.closedBall (0 : E) 1) ^ (1 / (Module.finrank ℝ E : ℝ)) ↔
      ∃ c : E, ∃ r : ℝ, 0 < r ∧ (K : Set E) = Metric.closedBall c r :=
  ConvexGeom.minkowskiSurfaceArea_eq_isoperimetric_iff_exists_eq_closedBall K hK

theorem hausdorff_closedBall_normalization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (Metric.closedBall (0 : E) 1) =
      (2 : ℝ≥0∞) ^ Module.finrank ℝ E :=
  ConvexGeom.hausdorffMeasure_closedBall_eq_two_pow

theorem volumetric_covering_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber ε (Metric.closedBall (0 : E) 1) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / (ε : ℝ) + 1) ^ Module.finrank ℝ E) :=
  ConvexGeom.coveringNumber_closedBall_le μ hε

theorem minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hKint : (interior (K : Set E)).Nonempty) :
    minkowskiSurfaceArea (K : Set E) =
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) : Measure E)
        (frontier (K : Set E)) :=
  ConvexGeom.minkowskiSurfaceArea_eq_euclideanHausdorffMeasure_frontier K hKint

/-! ### 4. Affine & Asymptotic Geometry -/

theorem john_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  obtain ⟨A, _, h1, h2⟩ := ConvexGeom.john_theorem K hint
  exact ⟨A, h1, h2⟩

theorem john_theorem_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Real.sqrt (Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1 := by
  obtain ⟨T, _, h1, h2⟩ := ConvexGeom.john_theorem_symmetric K hsym h0
  exact ⟨T, h1, h2⟩

theorem john_ellipsoid_uniqueness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    {T₁ T₂ : E →ₗ[ℝ] E} {c₁ c₂ : E}
    (hsub₁ : (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hsub₂ : (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hmax₁ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₁|)
    (hmax₂ : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (fun x => S x + b) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) →
        |LinearMap.det S| ≤ |LinearMap.det T₂|) :
    (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1 =
      (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1 ∧ c₁ = c₂ :=
  ConvexGeom.unique_max_det_inscribed_ellipsoid K hint hsub₁ hsub₂ hmax₁ hmax₂

theorem loewner_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ A : E ≃ᵃ[ℝ] E,
      (Module.finrank ℝ E : ℝ)⁻¹ • Metric.closedBall (0 : E) 1 ⊆ A '' (K : Set E) ∧
      A '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      (∀ (T : E →ₗ[ℝ] E) (c : E),
        A '' (K : Set E) ⊆ (fun x => T x + c) '' Metric.closedBall (0 : E) 1 →
          1 ≤ |LinearMap.det T|) := by
  obtain ⟨A, ⟨_, hmin⟩, h1, h2⟩ := ConvexGeom.loewner_theorem K hint
  exact ⟨A, h1, h2, hmin⟩

theorem loewner_theorem_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      (Real.sqrt (Module.finrank ℝ E : ℝ))⁻¹ • Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      T '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      (∀ (S : E →ₗ[ℝ] E) (c : E),
        T '' (K : Set E) ⊆ (fun x => S x + c) '' Metric.closedBall (0 : E) 1 →
          1 ≤ |LinearMap.det S|) := by
  obtain ⟨T, ⟨_, hmin⟩, _, h1, h2⟩ := ConvexGeom.loewner_theorem_symmetric K hsym h0
  exact ⟨T, h1, h2, hmin⟩

theorem loewner_ellipsoid_uniqueness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty)
    (T₁ T₂ : E ≃ₗ[ℝ] E) (c₁ c₂ : E)
    (h1 : (K : Set E) ⊆ (fun x => T₁ x + c₁) '' Metric.closedBall (0 : E) 1)
    (hmin1 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' Metric.closedBall (0 : E) 1 →
        |LinearMap.det (T₁ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|)
    (h2 : (K : Set E) ⊆ (fun x => T₂ x + c₂) '' Metric.closedBall (0 : E) 1)
    (hmin2 : ∀ (S : E →ₗ[ℝ] E) (b : E),
      (K : Set E) ⊆ (fun x => S x + b) '' Metric.closedBall (0 : E) 1 →
        |LinearMap.det (T₂ : E →ₗ[ℝ] E)| ≤ |LinearMap.det S|) :
    c₁ = c₂ ∧ (T₁ : E →ₗ[ℝ] E) '' Metric.closedBall (0 : E) 1 =
      (T₂ : E →ₗ[ℝ] E) '' Metric.closedBall (0 : E) 1 :=
  ConvexGeom.unique_min_det_enclosing_ellipsoid K hint T₁ T₂ c₁ c₂ h1 hmin1 h2 hmin2

theorem dvoretzky_rogers_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ConvexBody E) (hB : Metric.closedBall (0 : E) 1 ⊆ (K : Set E))
    (hmax : ∀ (T : E →ₗ[ℝ] E) (c : E),
      (fun x => T x + c) '' Metric.closedBall (0 : E) 1 ⊆ (K : Set E) → |LinearMap.det T| ≤ 1)
    (m : ℕ) (hm : m ≤ Module.finrank ℝ E) :
    ∃ e : Fin m → E, Orthonormal ℝ e ∧
      ∀ j : Fin m, Real.sqrt (((Module.finrank ℝ E - j.val : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
        gauge (K : Set E) (e j) :=
  ConvexGeom.dvoretzky_rogers_lemma K ⟨hB, hmax⟩ m hm

theorem banach_mazur_bound_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : ConvexBody E)
    (hKsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) (hK0 : (0 : E) ∈ interior (K : Set E))
    (hLsym : ∀ x ∈ (L : Set E), -x ∈ (L : Set E)) (hL0 : (0 : E) ∈ interior (L : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      (K : Set E) ⊆ T '' (L : Set E) ∧
      T '' (L : Set E) ⊆ (Module.finrank ℝ E : ℝ) • (K : Set E) := by
  obtain ⟨T₁, _, hB1, h1B⟩ := ConvexGeom.john_theorem_symmetric K hKsym hK0
  obtain ⟨T₂, _, hB2, h2B⟩ := ConvexGeom.john_theorem_symmetric L hLsym hL0
  set d := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  refine ⟨T₂.trans ((LinearEquiv.smulOfNeZero ℝ E (Real.sqrt d) hsq_ne).trans T₁.symm), ?_, ?_⟩
  · intro x hx
    rcases h1B ⟨x, hx, rfl⟩ with ⟨u, hu, hu_eq⟩
    rcases hB2 hu with ⟨y, hy, hTy⟩
    refine ⟨y, hy, ?_⟩
    change T₁.symm (Real.sqrt d • T₂ y) = x
    dsimp only at hu_eq
    rw [hTy, hu_eq, T₁.symm_apply_apply]
  · rintro _ ⟨y, hy, rfl⟩
    rcases h2B ⟨y, hy, rfl⟩ with ⟨u, hu, hu_eq⟩
    rcases hB1 hu with ⟨x, hx, hTx⟩
    refine ⟨x, hx, ?_⟩
    change d • x = T₁.symm (Real.sqrt d • T₂ y)
    rw [← hu_eq, smul_smul, Real.mul_self_sqrt hd_pos.le, ← hTx, ← map_smul, T₁.symm_apply_apply]

theorem banach_mazur_compactum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : ℕ → ConvexBody E)
    (hsym : ∀ n, ∀ x ∈ (K n : Set E), -x ∈ (K n : Set E))
    (h0 : ∀ n, (0 : E) ∈ interior (K n : Set E)) :
    ∃ (K₀ : ConvexBody E) (φ : ℕ → ℕ),
      (∀ x ∈ (K₀ : Set E), -x ∈ (K₀ : Set E)) ∧ (0 : E) ∈ interior (K₀ : Set E) ∧
      StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        ∃ T : E ≃ₗ[ℝ] E,
          (K (φ n) : Set E) ⊆ T '' (K₀ : Set E) ∧
          T '' (K₀ : Set E) ⊆ (1 + ε) • (K (φ n) : Set E) := by
  obtain ⟨K₀, φ, hK₀sym, hK₀0, hφ, htend⟩ :=
    ConvexGeom.exists_subseq_banachMazurDist_tendsto_one K hsym h0
  refine ⟨K₀, φ, hK₀sym, hK₀0, hφ, fun ε hε => ?_⟩
  filter_upwards [htend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with n hn
  have hne := ConvexGeom.banachMazurSet_nonempty (h0 (φ n)) (K (φ n)).isBounded hK₀0 K₀.isBounded
  obtain ⟨r, ⟨hr1, T, hsub1, hsub2⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hn
  refine ⟨T, hsub1, hsub2.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1ε : 0 < 1 + ε := by linarith
  have h0mem : (0 : E) ∈ (K (φ n) : Set E) := interior_subset (h0 (φ n))
  refine ⟨(r / (1 + ε)) • x, ?_, ?_⟩
  · have hconv := (K (φ n)).convex h0mem hx (a := 1 - r / (1 + ε)) (b := r / (1 + ε))
      (by rw [sub_nonneg, div_le_one h1ε]; exact hrlt.le)
      (div_nonneg (by linarith) h1ε.le) (by ring)
    simpa using hconv
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ _ h1ε.ne']

theorem ball_volume_ratio_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ T '' (K : Set E) ∧
      volume (T '' (K : Set E)) ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E :=
  ConvexGeom.ball_volume_ratio_symmetric K hsym h0

theorem ball_volume_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      Metric.closedBall (0 : E) 1 ⊆ e '' (K : Set E) ∧
      volume (e '' (K : Set E)) ≤
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          (Nat.factorial (Module.finrank ℝ E) : ℝ)) :=
  ConvexGeom.ball_volume_ratio K hint

theorem barthe_outer_volume_ratio_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      T '' (K : Set E) ⊆ Metric.closedBall (0 : E) 1 ∧
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E / (Nat.factorial (Module.finrank ℝ E) : ℝ)) ≤
        volume (T '' (K : Set E)) :=
  ConvexGeom.barthe_outer_volume_ratio_symmetric K hsym h0

theorem ball_reverse_isoperimetric_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ T : E ≃ₗ[ℝ] E,
      minkowskiSurfaceArea (T '' (K : Set E)) ≤
        (2 * (Module.finrank ℝ E : ℝ≥0∞)) *
          volume (T '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.ball_reverse_isoperimetric_symmetric K hsym h0

theorem ball_reverse_isoperimetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E,
      minkowskiSurfaceArea (e '' (K : Set E)) ≤
        (Module.finrank ℝ E : ℝ≥0∞) *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            ((Module.finrank ℝ E : ℝ) + 1) ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) /
            (Nat.factorial (Module.finrank ℝ E) : ℝ)) ^ (1 / (Module.finrank ℝ E : ℝ)) *
          volume (e '' (K : Set E)) ^
            (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (Module.finrank ℝ E : ℝ)) :=
  ConvexGeom.ball_reverse_isoperimetric K hint

theorem dvoretzky_theorem_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2)
    (hd : (32 / ε) ^ (((k : ℝ) + 1) / 2) * Real.log (32 / ε) ≤ (Module.finrank ℝ E : ℝ)) :
    ∃ (F : Submodule ℝ E) (T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] F),
      Module.finrank ℝ F = k ∧
      (∀ w : EuclideanSpace ℝ (Fin k),
        ‖w‖ / (1 + ε) ≤ gauge (K : Set E) (T w : E) ∧ gauge (K : Set E) (T w : E) ≤ ‖w‖) ∧
      let S := (F.subtype.comp T.toLinearMap) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      S ⊆ (K : Set E) ∩ (F : Set E) ∧ (K : Set E) ∩ (F : Set E) ⊆ (1 + ε) • S :=
  ConvexGeom.dvoretzky_theorem_polynomial K h0 hk hε hε₂ hd

theorem blaschke_santalo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    ∃ z ∈ interior (K : Set E),
      volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x - z, y⟫ ≤ 1} ≤
        volume (Metric.closedBall (0 : E) 1) ^ 2 := by
  obtain ⟨z, hz, hmin⟩ := ConvexGeom.exists_santaloPoint K hne
  refine ⟨z, hz, ?_⟩
  rw [mahlerVolumeAt_eq]
  exact hmin.trans_le (ConvexGeom.blaschke_santalo K hne)

theorem blaschke_santalo_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1} ≤
      volume (Metric.closedBall (0 : E) 1) ^ 2 :=
  ConvexGeom.blaschke_santalo_symmetric K hsym h0

theorem blaschke_santalo_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hne : (interior (K : Set E)).Nonempty) :
    (⨅ z : interior (K : Set E),
      volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x - z.val, y⟫ ≤ 1}) =
        volume (Metric.closedBall (0 : E) 1) ^ 2 ↔
      ∃ A : E ≃ᵃ[ℝ] E, (K : Set E) = A '' Metric.closedBall (0 : E) 1 := by
  simp_rw [mahlerVolumeAt_eq]
  exact ConvexGeom.santaloMahlerVolume_eq_iff_exists_eq_affine_ellipsoid K hne

theorem blaschke_santalo_equality_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume (K : Set E) * volume {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1} =
        volume (Metric.closedBall (0 : E) 1) ^ 2 ↔
      ∃ L : E ≃ₗ[ℝ] E, (K : Set E) = L '' Metric.closedBall (0 : E) 1 :=
  ConvexGeom.mahlerVolume_eq_iff_exists_eq_ellipsoid volume K hsym h0

theorem dual_urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) :
    (volume.real (Metric.closedBall (0 : E) 1) /
        volume.real {y : E | ∀ x ∈ (K : Set E), ⟪x, y⟫ ≤ 1}) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K :=
  ConvexGeom.dual_urysohn_inequality K h0

theorem urysohn_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) ≤
      meanWidth K :=
  ConvexGeom.urysohn_inequality K

theorem urysohn_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        (1 / (Module.finrank ℝ E : ℝ)) =
      meanWidth K ↔
    ∃ (c : E) (r : ℝ), 0 ≤ r ∧ (K : Set E) = Metric.closedBall c r :=
  ConvexGeom.urysohn_inequality_eq_iff_exists_eq_closedBall K

theorem isotropic_position_existence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) :
    ∃ (A : E ≃ᵃ[ℝ] E) (L : ℝ), 0 < L ∧
      volume.real (A '' (K : Set E)) = 1 ∧
      (⨍ x in A '' (K : Set E), x ∂volume) = 0 ∧
      ∀ v : E, (⨍ x in A '' (K : Set E), ⟪x, v⟫ ^ 2 ∂volume) = L ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨A, K', hK'_eq, hIso⟩ := ConvexGeom.exists_isotropicPosition K hK
  have hK'0 : volume (K' : Set E) ≠ 0 := by
    intro h0
    have h1 := hIso.1
    rw [Measure.real, h0, ENNReal.toReal_zero] at h1
    norm_num at h1
  refine ⟨A, ConvexGeom.isotropicConstant K', ConvexGeom.isotropicConstant_pos K' hK'0, ?_, ?_,
    fun v => ?_⟩
  · rw [← hK'_eq]; exact hIso.1
  · rw [← hK'_eq]; exact hIso.2.1
  · rw [← hK'_eq, setAverage_eq, hIso.1, inv_one, one_smul]
    exact hIso.integral_inner_sq v

theorem isotropic_constant_ball_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) {L : ℝ} (hvol : volume.real (K : Set E) = 1)
    (hiso : ∀ v : E, (⨍ x in (K : Set E), ⟪x, v⟫ ^ 2 ∂volume) = L ^ 2 * ‖v‖ ^ 2) :
    ((Module.finrank ℝ E : ℝ) + 2)⁻¹ *
      volume.real (Metric.closedBall (0 : E) 1) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤
      L ^ 2 := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let b := stdOrthonormalBasis ℝ E
  have hsum_int :
      ∫ x in (K : Set E), ‖x‖ ^ 2 = (d : ℝ) * L ^ 2 := by
    have hnorm : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪x, b i⟫ ^ 2 := fun x => by
      have h := b.sum_sq_inner_right x
      simpa [real_inner_comm] using h.symm
    have hint : ∀ i, IntegrableOn (fun x : E => ⟪x, b i⟫ ^ 2) (K : Set E) volume := fun i =>
      ((continuous_id.inner continuous_const).pow 2).continuousOn.integrableOn_compact K.isCompact
    simp_rw [hnorm]
    rw [integral_finsetSum _ fun i _ => hint i]
    have hterm : ∀ i, ∫ x in (K : Set E), ⟪x, b i⟫ ^ 2 = L ^ 2 := fun i => by
      have hi := hiso (b i)
      rw [setAverage_eq, hvol, inv_one, one_smul, b.orthonormal.1 i, one_pow, mul_one] at hi
      exact hi
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hlow := ConvexGeom.setIntegral_norm_sub_sq_ge_of_volume K.isCompact.isClosed.measurableSet
    K.isCompact.measure_lt_top.ne (0 : E)
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      K.isCompact)
  simp only [sub_zero, hvol, Real.one_rpow, mul_one] at hlow
  rw [hsum_int] at hlow
  have hlow' : (d : ℝ) * (((d : ℝ) + 2)⁻¹ *
      volume.real (Metric.closedBall (0 : E) 1) ^ (-(2 : ℝ) / (d : ℝ))) ≤ (d : ℝ) * L ^ 2 := by
    simpa [div_eq_mul_inv, mul_assoc] using hlow
  exact le_of_mul_le_mul_left hlow' hd_pos

theorem fradelizi_central_section {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) (t : ℝ) :
    let c := ⨍ x in (K : Set E), x ∂volume
    volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + t • u + (w : E) ∈ (K : Set E)} ≤
      Real.exp 1 *
        volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + (w : E) ∈ (K : Set E)} := by
  dsimp only
  have h1 := orthoSlice_eq (K : Set E) hu (⨍ x in (K : Set E), x ∂volume) t
  have h0 := orthoSlice_eq (K : Set E) hu (⨍ x in (K : Set E), x ∂volume) 0
  simp only [zero_smul, add_zero] at h0
  rw [h1, h0]
  exact ConvexGeom.fradelizi_central_section K hK hu hd2 t

theorem hensley_slice_bounds_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hsym : ∀ x ∈ (K : Set E), -x ∈ (K : Set E))
    (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1) (hd2 : 2 ≤ Module.finrank ℝ E) :
    let S_u :=
      volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | (w : E) ∈ (K : Set E)} /
        volume.real (K : Set E)
    let σ_sq := ⨍ x in (K : Set E), ⟪x, u⟫ ^ 2 ∂volume
    1 / 12 ≤ S_u ^ 2 * σ_sq ∧ S_u ^ 2 * σ_sq ≤ 1 / 2 := by
  dsimp only
  have h0 := orthoSlice_eq (K : Set E) hu 0 0
  simp only [zero_smul, add_zero, zero_add, neg_zero, zero_vadd] at h0
  have hcov : ⟪ConvexGeom.covarianceOp volume K u, u⟫ = ⨍ x in (K : Set E), ⟪x, u⟫ ^ 2 ∂volume := by
    rw [ConvexGeom.inner_covarianceOp_self,
      ConvexGeom.centroid_eq_zero_of_isOriginSymmetric volume K hsym]
    simp
  have hH := ConvexGeom.hensley_slice_bounds_symmetric K hsym hK hu hd2
  dsimp only at hH
  rwa [h0, ← hcov]

theorem hensley_slice_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hK : volume (K : Set E) ≠ 0) {u : E} (hu : ‖u‖ = 1)
    (hd2 : 2 ≤ Module.finrank ℝ E) :
    let c := ⨍ x in (K : Set E), x ∂volume
    let S_u :=
      volume.real {w : (Submodule.span ℝ ({u} : Set E))ᗮ | c + (w : E) ∈ (K : Set E)} /
        volume.real (K : Set E)
    let σ_sq := ⨍ x in (K : Set E), ⟪x - c, u⟫ ^ 2 ∂volume
    1 / (12 * Real.exp 2) ≤ S_u ^ 2 * σ_sq ∧ S_u ^ 2 * σ_sq ≤ 2 / 3 := by
  dsimp only
  have h0 := orthoSlice_eq (K : Set E) hu (⨍ x in (K : Set E), x ∂volume) 0
  simp only [zero_smul, add_zero] at h0
  have hcov : ⟪ConvexGeom.covarianceOp volume K u, u⟫ =
      ⨍ x in (K : Set E), ⟪x - ⨍ y in (K : Set E), y ∂volume, u⟫ ^ 2 ∂volume :=
    ConvexGeom.inner_covarianceOp_self volume K u
  have hH := ConvexGeom.hensley_slice_bounds K hK hu hd2
  dsimp only at hH
  rwa [h0, ← hcov]

/-! ### 5. Analysis, Integral Inequalities & Probability -/

theorem loomis_whitney {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ E) {K : Set E} (hKc : IsCompact K) :
    volume K ^ (n + 1) ≤
      ∏ i : Fin (n + 2),
        volume ((fun x : E => Fin.removeNth i (WithLp.ofLp (b.repr x))) '' K) :=
  ConvexGeom.loomis_whitney b hKc

theorem brascamp_lieb_geometric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    {B : ∀ i, E →ₗ[ℝ] F i} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hB_iso : ∀ i, B i ∘ₗ LinearMap.adjoint (B i) = LinearMap.id)
    (h_decomp : ∑ i, c i • (LinearMap.adjoint (B i) ∘ₗ B i) = LinearMap.id)
    {f : ∀ i, F i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : E, ∏ i, f i (B i x) ^ c i ≤ ∏ i, (∫⁻ y : F i, f i y) ^ c i :=
  ConvexGeom.brascamp_lieb_geometric ⟨hc, hB_iso, h_decomp⟩ hf

theorem reverse_brascamp_lieb_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {u : ι → E} {c : ι → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i, 0 < c i)
    (hid : ∀ x : E, ∑ i, (c i * ⟪u i, x⟫) • u i = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {H : E → ℝ≥0∞}
    (hdom : ∀ y : ι → ℝ, ∏ i, f i (y i) ^ c i ≤ H (∑ i, (c i * y i) • u i)) :
    ∏ i, (∫⁻ t : ℝ, f i t) ^ c i ≤ ∫⁻ z : E, H z :=
  ConvexGeom.reverse_brascamp_lieb_rankOne (mk_john_decomp hu hc hid) hf hdom

theorem gaussian_lipschitz_concentration {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : E → ℝ} (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.stdGaussian E
        {x : E | t ≤ |f x - ∫ y : E, f y ∂ProbabilityTheory.stdGaussian E|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (L : ℝ) ^ 2))) :=
  ConvexGeom.gaussian_lipschitz_concentration_mean hL hf ht

theorem borell_lemma {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) {A : Set E} (hAm : MeasurableSet A)
    (hAc : Convex ℝ A) (hAs : ∀ x ∈ A, -x ∈ A)
    (hA_pos : 0 < μ.real A) {t : ℝ} (ht : 1 < t)
    (htA : MeasurableSet (t • A)) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) :=
  ConvexGeom.borell_lemma hμ hAm hAc hAs hA_pos ht htA

theorem kahane_khintchine_logConcave {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsLogConcaveMeasure μ) (N : Seminorm ℝ E) (hNm : Measurable N)
    (hNint : Integrable N μ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x => N x ^ p) μ ∧
      (∫ x, N x ^ p ∂μ) ^ (1 / p) ≤ (24 / Real.log 2) * p * ∫ x, N x ∂μ :=
  ConvexGeom.logConcave_lp_le_l1_seminorm hμ N hNm hNint hp

theorem localization_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (hμ₀_lc : IsLogConcaveMeasure μ₀) (hμ₀_supp : μ₀ Kᶜ = 0)
    (hμ₀_g : 0 ≤ ∫ x, g x ∂μ₀) :
    ∃ (x₀ v : E) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (a b : ℝ),
      a ≤ b ∧
      IsLogConcaveMeasure ν ∧
      ν (Set.Icc a b)ᶜ = 0 ∧
      (∀ t ∈ Set.Icc a b, x₀ + t • v ∈ K) ∧
      0 ≤ ∫ t, g (x₀ + t • v) ∂ν ∧
      ∫ x, f x ∂μ₀ ≤ ∫ t, f (x₀ + t • v) ∂ν :=
  ConvexGeom.localization_theorem hKc hKconv hf hg hμ₀_lc hμ₀_supp hμ₀_g

theorem remez_inequality_1d {k : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc a b)
    (hSpos : 0 < volume.real S) {M : ℝ} (hM : ∀ x ∈ S, |P.eval x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |P.eval x| ≤ (6 * Real.exp 1 * (b - a) / volume.real S) ^ k * M :=
  ConvexGeom.remez_inequality_1d hk P hdeg hab hSm hSsub hSpos hM

theorem carbery_wright {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_lc : IsLogConcaveMeasure μ)
    {p : E → ℝ} (hp_cont : Continuous p) (hp_int : Integrable p μ)
    {k : ℕ} (hk : 1 ≤ k)
    (hp_deg : ∀ x v : E, ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ ∀ s : ℝ, p (x + s • v) = P.eval s)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x : E | |p x| ≤ t} * (∫ x, |p x| ∂μ) ^ (1 / (k : ℝ)) ≤
      (432 * 60 * Real.exp 5) * k * t ^ (1 / (k : ℝ)) :=
  ConvexGeom.carbery_wright hμ_lc hp_cont hp_int hk hp_deg ht

theorem schlafli_sign_vectors {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (hd : 1 ≤ Module.finrank ℝ E) (hN : 1 ≤ N) {v : Fin N → E}
    (hgp : ∀ s : Finset (Fin N), s.card ≤ Module.finrank ℝ E →
      LinearIndependent ℝ (fun i : s => v i)) :
    Nat.card {ε : Fin N → Bool //
      ∃ f : E →ₗ[ℝ] ℝ, ∀ i : Fin N, 0 < f ((if ε i then (1 : ℝ) else -1) • v i)} =
      2 * ∑ i ∈ Finset.range (Module.finrank ℝ E), (N - 1).choose i := by
  rw [← ConvexGeom.schlafliNumber_def]
  exact ConvexGeom.card_strictSignVectors_eq_schlafliNumber hd hN hgp

theorem wendel_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Measure E} [IsProbabilityMeasure φ] [φ.IsNegInvariant]
    (hdiff : ∀ f : E →ₗ[ℝ] ℝ, f ≠ 0 → φ (LinearMap.ker f) = 0)
    {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hd : 1 ≤ Module.finrank ℝ E) (hN : Module.finrank ℝ E < Fintype.card ι)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) φ P) :
    P.real {ω | (0 : E) ∉ convexHull ℝ (Set.range (X · ω))} =
      (∑ i ∈ Finset.range (Module.finrank ℝ E), ((Fintype.card ι - 1).choose i : ℝ)) /
        (2 : ℝ) ^ (Fintype.card ι - 1) := by
  let _ : ConvexGeom.IsHyperplaneDiffuse φ := ⟨hdiff⟩
  rw [← ConvexGeom.wendelProb_def]
  exact ConvexGeom.measureReal_zero_notMem_convexHull_eq_wendelProb hd hN hindep hlaw

/-! ### 6. Spherical & Integral Geometry -/

theorem sphereProb_eq_normalized_euclideanHausdorffMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ((Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) Set.univ)⁻¹ •
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E - 1) :
        Measure (Metric.sphere (0 : E) 1)) =
    sphereProb (E := E) :=
  ConvexGeom.normalized_euclideanHausdorffMeasure_sphere_eq_sphereProb

theorem eq_sphereProb_of_isOrthogonalInvariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E,
      Measure.map U (Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) =
        Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν) :
    ν = sphereProb (E := E) := by
  refine ConvexGeom.eq_sphereProb_of_isOrthogonalInvariant ν fun U => ?_
  have hι : MeasurableEmbedding (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
    MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet
  have hU_meas : Measurable (U : E → E) := U.continuous.measurable
  have hS_meas : Measurable (ConvexGeom.sphereMap U) :=
    (ConvexGeom.sphereMap U).continuous.measurable
  have hmap_eq :
      Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E)
        (Measure.map (ConvexGeom.sphereMap U) ν) =
      Measure.map (Subtype.val : Metric.sphere (0 : E) 1 → E) ν := by
    rw [Measure.map_map hι.measurable hS_meas]
    have hcomp : ((Subtype.val : Metric.sphere (0 : E) 1 → E) ∘ ConvexGeom.sphereMap U) =
        (U : E → E) ∘ (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
      funext fun u => ConvexGeom.sphereMap_coe U u
    rw [hcomp, ← Measure.map_map hU_meas hι.measurable, hinv U]
  ext s hs
  have h1 := congrArg (fun m : Measure E => m (Subtype.val '' s)) hmap_eq
  rw [Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hs),
    Measure.map_apply hι.measurable (hι.measurableSet_image.mpr hs),
    Set.preimage_image_eq s Subtype.val_injective] at h1
  exact h1

theorem spherical_law_of_cosines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (InnerProductGeometry.angle u v) =
      Real.cos (InnerProductGeometry.angle w u) * Real.cos (InnerProductGeometry.angle w v) +
        Real.sin (InnerProductGeometry.angle w u) * Real.sin (InnerProductGeometry.angle w v) *
          Real.cos (InnerProductGeometry.angle (u - ⟪u, w⟫ • w) (v - ⟪v, w⟫ • w)) :=
  ConvexGeom.spherical_law_of_cosines hu hv hw

theorem spherical_law_of_sines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : Real.sin (InnerProductGeometry.angle u v) ≠ 0)
    (hvw : Real.sin (InnerProductGeometry.angle v w) ≠ 0)
    (hwu : Real.sin (InnerProductGeometry.angle w u) ≠ 0) :
    Real.sin (InnerProductGeometry.angle (u - ⟪u, w⟫ • w) (v - ⟪v, w⟫ • w)) /
        Real.sin (InnerProductGeometry.angle u v) =
      Real.sin (InnerProductGeometry.angle (v - ⟪v, u⟫ • u) (w - ⟪w, u⟫ • u)) /
        Real.sin (InnerProductGeometry.angle v w) :=
  ConvexGeom.spherical_law_of_sines hu hv hw huv hvw hwu

theorem ball_spherical_cap_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (sphereProb (E := E)).real {u : Metric.sphere (0 : E) 1 | h ≤ ⟪u.val, e⟫} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) * h ^ 2 / 2) :=
  ConvexGeom.sphereProb_sphereCap_le_exp he hh0 hh1

theorem spherical_lipschitz_concentration {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} (hL : 0 < L) {f : Metric.sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f) {m : ℝ}
    (hm_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | f u ≤ m})
    (hm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ sphereProb (E := E) {u | m ≤ f u})
    {t : ℝ} (ht : 0 ≤ t) :
    sphereProb (E := E) {u | t < |f u - m|} ≤
      ENNReal.ofReal
        ((17 / 8) * Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (4 * (L : ℝ) ^ 2))) :=
  ConvexGeom.spherical_lipschitz_concentration_median hL hf hm_le hm_ge ht

theorem miles_random_simplex_second_moment {d : ℕ} [NeZero d] :
    let F := EuclideanSpace ℝ (Fin d)
    let μ := Measure.pi (fun _ : Fin (d + 1) => sphereProb (E := F))
    ∫ U : Fin (d + 1) → Metric.sphere (0 : F) 1,
      (volume.real (convexHull ℝ (Set.range fun i => (U i : F)))) ^ 2 ∂μ =
      ((d : ℝ) + 1) / ((d.factorial : ℝ) * (d : ℝ) ^ d) :=
  ConvexGeom.integral_volume_sq_random_spherical_simplex

private noncomputable def sphereEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    Metric.sphere (0 : E₁) 1 ≃ₜ Metric.sphere (0 : E₂) 1 where
  toFun u := ⟨U u.val, by simp⟩
  invFun v := ⟨U.symm v.val, by simp⟩
  left_inv u := by ext; simp
  right_inv v := by ext; simp
  continuous_toFun := (U.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma measurePreserving_sphereEquiv_toSphere {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    MeasurePreserving (sphereEquiv U)
      (volume : Measure E₁).toSphere (volume : Measure E₂).toSphere := by
  refine ⟨(sphereEquiv U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv U).continuous.measurable hs,
    (volume : Measure E₁).toSphere_apply' ((sphereEquiv U).continuous.measurable hs),
    (volume : Measure E₂).toSphere_apply' hs]
  congr 1
  · rw [U.finrank_eq]
  have hpre : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereEquiv U ⁻¹' s)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, hUs, rfl⟩, rfl⟩
      exact ⟨t, ht, U u, ⟨U u, by simpa [Metric.mem_sphere, dist_zero_right] using hu, hUs, rfl⟩,
        by rw [map_smul]⟩
    · rintro ⟨t, ht, _, ⟨v, hv, hvs, rfl⟩, hUx⟩
      refine ⟨t, ht, U.symm v,
        ⟨U.symm v, by simpa [Metric.mem_sphere, dist_zero_right] using hv, ?_, rfl⟩, ?_⟩
      · show sphereEquiv U ⟨U.symm v, _⟩ ∈ s
        have heq : sphereEquiv U ⟨U.symm v,
            by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩ = ⟨v, hv⟩ := by
          ext; simp [sphereEquiv]
        rwa [heq]
      · apply U.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hUx]
  rw [hpre, U.measurePreserving.measure_preimage
    (ConvexGeom.measurableSet_sphericalSector hs one_pos).nullMeasurableSet]

private lemma toSphere_univ_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    (volume : Measure E₂).toSphere Set.univ = (volume : Measure E₁).toSphere Set.univ := by
  have hmp := measurePreserving_sphereEquiv_toSphere U
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable .univ, Set.preimage_univ]

private lemma measurePreserving_sphereEquiv_sphereProb {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    MeasurePreserving (sphereEquiv U) (sphereProb (E := E₁)) (sphereProb (E := E₂)) := by
  have hmp := measurePreserving_sphereEquiv_toSphere U
  refine ⟨hmp.measurable, ?_⟩
  rw [sphereProb, sphereProb, Measure.map_smul, hmp.map_eq, toSphere_univ_eq U]
  exact hmp.measurable.aemeasurable

private lemma volume_convexHull_range_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {k : ℕ} (φ : E₁ ≃ₗᵢ[ℝ] E₂) (v : Fin k → E₁) :
    volume (convexHull ℝ (Set.range fun i => φ (v i))) =
      volume (convexHull ℝ (Set.range v)) := by
  have hpre : convexHull ℝ (Set.range v) =
      φ ⁻¹' convexHull ℝ (Set.range fun i => φ (v i)) := by
    have hmap : φ.toLinearMap.toAffineMap '' convexHull ℝ (Set.range v) =
        convexHull ℝ (Set.range fun i => φ (v i)) := by
      rw [AffineMap.image_convexHull, ← Set.range_comp]; rfl
    ext x
    simp only [Set.mem_preimage, ← hmap]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← φ.injective hyx]⟩
  have hmeas : NullMeasurableSet (convexHull ℝ (Set.range fun i => φ (v i))) volume :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  rw [← φ.measurePreserving.measure_preimage hmeas, ← hpre]

private noncomputable def hyperplaneIso {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (u : Metric.sphere (0 : E) 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (Submodule.span ℝ ({u.val} : Set E))ᗮ := by
  let u' : Fin (n + 1) → ℝ := (b.repr u.val).ofLp
  have hu' : dotProduct u' u' = 1 := by
    have h1 : ‖b.repr u.val‖ ^ 2 = 1 := by
      rw [b.repr.norm_map, mem_sphere_zero_iff_norm.mp u.property, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [u', dotProduct, sq, Real.norm_eq_abs, sq_abs] using h1
  have hmem : ∀ y : EuclideanSpace ℝ (Fin n),
      b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y.ofLp)) ∈
        (Submodule.span ℝ ({u.val} : Set E))ᗮ := fun y => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [← b.repr.inner_map_map, b.repr.apply_symm_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [u', dotProduct_comm] using ConvexGeom.dot_hyperplaneEmbed_eq_zero hu' y.ofLp
  let lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Submodule.span ℝ ({u.val} : Set E))ᗮ :=
    { toFun := fun y =>
        ⟨b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y.ofLp)), hmem y⟩
      map_add' := fun y₁ y₂ => by
        ext1
        change b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' (y₁.ofLp + y₂.ofLp))) =
          b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y₁.ofLp)) +
            b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y₂.ofLp))
        rw [← map_add]
        congr 1
        ext i
        dsimp only [ConvexGeom.hyperplaneEmbed]
        have hcons : Fin.cons (α := fun _ => ℝ) (0 : ℝ) (y₁.ofLp + y₂.ofLp) =
            Fin.cons (α := fun _ => ℝ) (0 : ℝ) y₁.ofLp +
              Fin.cons (α := fun _ => ℝ) (0 : ℝ) y₂.ofLp := by
          ext j; refine Fin.cases (by simp) (fun k => by simp) j
        split_ifs
        · have hlin := congrFun ((ConvexGeom.householderLinearMap u').map_add
            (Fin.cons 0 y₁.ofLp) (Fin.cons 0 y₂.ofLp)) i
          simpa [hcons, ConvexGeom.householderLinearMap] using hlin
        · have hlin := congrFun ((ConvexGeom.householderLinearMap (-u')).map_add
            (Fin.cons 0 y₁.ofLp) (Fin.cons 0 y₂.ofLp)) i
          simpa [hcons, ConvexGeom.householderLinearMap] using hlin
      map_smul' := fun c y => by
        ext1
        change b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' (c • y.ofLp))) =
          c • b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y.ofLp))
        rw [← map_smul]
        congr 1
        ext i
        dsimp only [ConvexGeom.hyperplaneEmbed]
        have hcons : Fin.cons (α := fun _ => ℝ) (0 : ℝ) (c • y.ofLp) =
            c • Fin.cons (α := fun _ => ℝ) (0 : ℝ) y.ofLp := by
          ext j; refine Fin.cases (by simp) (fun k => by simp) j
        split_ifs
        · rw [hcons]
          exact congrFun ((ConvexGeom.householderLinearMap u').map_smul
            c (Fin.cons 0 y.ofLp)) i
        · rw [hcons]
          exact congrFun ((ConvexGeom.householderLinearMap (-u')).map_smul
            c (Fin.cons 0 y.ofLp)) i }
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin n), ‖lin y‖ = ‖y‖ := fun y => by
    have hsq : ‖lin y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖b.repr.symm (WithLp.toLp 2 (ConvexGeom.hyperplaneEmbed u' y.ofLp))‖ ^ 2 = ‖y‖ ^ 2
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot := ConvexGeom.hyperplaneEmbed_dot_eq hu' y.ofLp y.ofLp
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hdot
    nlinarith [norm_nonneg (lin y), norm_nonneg y]
  have hinj : Function.Injective lin := by
    intro y₁ y₂ h
    have h0 : ‖lin (y₁ - y₂)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hnorm, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (Submodule.span ℝ ({u.val} : Set E))ᗮ := by
    have hu_ne : u.val ≠ 0 := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp u.property
      simp [h0] at this
    have hE : Module.finrank ℝ E = n + 1 := by
      rw [b.repr.finrank_eq, finrank_euclideanSpace_fin]
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({u.val} : Set E)) = 1 :=
      finrank_span_singleton hu_ne
    have hsum := (Submodule.span ℝ ({u.val} : Set E)).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin]
    omega
  have hbij : Function.Bijective lin :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact
    { LinearEquiv.ofBijective lin hbij with
      norm_map' := hnorm }

theorem affine_blaschke_petkantschin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {f : (Fin (Module.finrank ℝ E) → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin (Module.finrank ℝ E) → E, f x =
      (2 : ℝ≥0∞)⁻¹ * ((Module.finrank ℝ E - 1).factorial : ℝ≥0∞) *
        ∫⁻ u : Metric.sphere (0 : E) 1,
          (∫⁻ p : ℝ,
            ∫⁻ y : Fin (Module.finrank ℝ E) → (Submodule.span ℝ ({u.val} : Set E))ᗮ,
              volume (convexHull ℝ (Set.range y)) *
                f (fun i => p • u.val + (y i : E)))
        ∂(volume : Measure E).toSphere := by
  let d := Module.finrank ℝ E
  let n := d - 1
  have hd : n + 1 = d := Nat.sub_add_cancel Module.finrank_pos
  let eIdx : Fin (n + 1) ≃ Fin d := finCongr hd
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex eIdx.symm
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let eL : (Fin (n + 1) → E') ≃ᵐ (Fin d → E) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => E') eIdx).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin d => b.repr.symm.toHomeomorph.toMeasurableEquiv)
  let g : (Fin (n + 1) → E') → ℝ≥0∞ := f ∘ eL
  have hg : Measurable g := hf.comp eL.measurable
  have hbp := ConvexGeom.lintegral_affineBlaschkePetkantschin hg
  dsimp only at hbp
  -- Transfer LHS from `Fin (n + 1) → E'` to `Fin d → E`
  have heL : MeasurePreserving eL volume volume :=
    (MeasureTheory.volume_preserving_pi fun _ => b.repr.symm.measurePreserving).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin d => (volume : Measure E')) eIdx)
  have hLHS : ∫⁻ x : Fin d → E, f x = ∫⁻ x : Fin (n + 1) → E', g x := by
    rw [← heL.lintegral_comp_emb eL.measurableEmbedding]
    rfl
  rw [hLHS, hbp]
  -- Transfer outer `u`-integral from `S(E')` to `S(E)`
  have hU := measurePreserving_sphereEquiv_toSphere b.repr.symm
  rw [← hU.lintegral_comp_emb (sphereEquiv b.repr.symm).toMeasurableEquiv.measurableEmbedding]
  rw [mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  congr 1
  refine lintegral_congr fun u' => ?_
  set u : Metric.sphere (0 : E) 1 := sphereEquiv b.repr.symm u'
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  -- Transfer inner `y`-integral from `Fin (n + 1) → Fin n → ℝ` to `Fin d → H u`
  let φ := hyperplaneIso b u
  let eY : (Fin (n + 1) → Fin n → ℝ) ≃ᵐ
      (Fin d → (Submodule.span ℝ ({u.val} : Set E))ᗮ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => Fin n → ℝ) eIdx).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin d =>
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans φ.toHomeomorph.toMeasurableEquiv)
  have heY : MeasurePreserving eY volume volume :=
    (MeasureTheory.volume_preserving_pi fun _ =>
      φ.measurePreserving.comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin d => (volume : Measure (Fin n → ℝ))) eIdx)
  rw [← heY.lintegral_comp_emb eY.measurableEmbedding]
  refine lintegral_congr fun y => ?_
  have hvol : (n.factorial : ℝ≥0∞) * volume (convexHull ℝ (Set.range (eY y))) =
      ENNReal.ofReal |(ConvexGeom.simplexEdgeMatrix y).det| := by
    have hrange : Set.range (eY y) =
        Set.range (fun j : Fin (n + 1) => φ (WithLp.toLp 2 (y j))) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨eIdx.symm i, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨eIdx j, by change φ (WithLp.toLp 2 (y (eIdx.symm (eIdx j)))) = _; simp⟩
    rw [hrange, volume_convexHull_range_linearIsometryEquiv,
      ConvexGeom.volume_convexHull_simplex_euclideanSpace_matrix]
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  have hpt : (fun i : Fin d => p • u.val + (eY y i : E)) =
      fun i => b.repr.symm (ConvexGeom.bpHyperplaneMap u' p y (eIdx.symm i)) := by
    ext i
    have hu' : b.repr u.val = u'.val := by simp [u, sphereEquiv]
    change p • b.repr.symm u'.val +
        b.repr.symm (WithLp.toLp 2
          (ConvexGeom.hyperplaneEmbed (b.repr u.val).ofLp (y (eIdx.symm i)))) =
      b.repr.symm (WithLp.toLp 2
        (p • u'.val.ofLp + ConvexGeom.hyperplaneEmbed u'.val.ofLp (y (eIdx.symm i))))
    rw [hu', ← map_smul, ← map_add]
    congr 1
  rw [← mul_assoc, hvol, hpt]
  rfl

theorem spherical_blaschke_petkantschin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E)
    {f : (Fin (Module.finrank ℝ E) → E) → ℝ≥0∞} (hf : Measurable f) :
    let d := Module.finrank ℝ E
    ∫⁻ w : Fin d → Metric.sphere (0 : E) 1, f (fun i => (w i : E))
      ∂Measure.pi (fun _ : Fin d => sphereProb (E := E)) =
      ((d - 1).factorial : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ *
        ∫⁻ u : Metric.sphere (0 : E) 1,
          ((volume : Measure (Submodule.span ℝ ({u.val} : Set E))ᗮ).toSphere Set.univ ^ d /
              (volume : Measure E).toSphere Set.univ ^ (d - 1)) *
            ∫⁻ p in Set.Ioo (-1 : ℝ) 1,
              ENNReal.ofReal ((1 - p ^ 2) ^ ((((d - 1 : ℕ) : ℝ) ^ 2 - 2) / 2)) *
                ∫⁻ v : Fin d → Metric.sphere (0 : (Submodule.span ℝ ({u.val} : Set E))ᗮ) 1,
                  volume (convexHull ℝ
                    (Set.range fun i => (v i : (Submodule.span ℝ ({u.val} : Set E))ᗮ))) *
                    f (fun i =>
                      p • u.val + Real.sqrt (1 - p ^ 2) •
                        ((v i : (Submodule.span ℝ ({u.val} : Set E))ᗮ) : E))
                ∂Measure.pi
                  (fun _ : Fin d => sphereProb (E := (Submodule.span ℝ ({u.val} : Set E))ᗮ))
              ∂volume ∂(sphereProb (E := E)) := by
  intro d
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) hd)
  set m := d - 2
  have hm2 : m + 2 = d := by omega
  have hm1 : m + 1 = d - 1 := by omega
  let eIdx : Fin (m + 2) ≃ Fin d := finCongr hm2
  let b : OrthonormalBasis (Fin (m + 2)) ℝ E := (stdOrthonormalBasis ℝ E).reindex eIdx.symm
  let E' := EuclideanSpace ℝ (Fin (m + 2))
  let F' := EuclideanSpace ℝ (Fin (m + 1))
  let g : (Fin (m + 2) → Metric.sphere (0 : E') 1) → ℝ≥0∞ :=
    f ∘ fun w i => b.repr.symm ((w (eIdx.symm i) : E'))
  have hg : Measurable g :=
    hf.comp (Measurable.of_eval fun i =>
      b.repr.symm.continuous.measurable.comp
        (measurable_subtypeVal.comp (measurable_pi_apply (eIdx.symm i))))
  have hbp := ConvexGeom.lintegral_sphericalBlaschkePetkantschin_sphereProb hg
  dsimp only at hbp
  -- Transfer LHS
  let eL : (Fin (m + 2) → Metric.sphere (0 : E') 1) ≃ᵐ (Fin d → Metric.sphere (0 : E) 1) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => Metric.sphere (0 : E') 1) eIdx).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin d =>
        (sphereEquiv b.repr.symm).toMeasurableEquiv)
  have heL : MeasurePreserving eL
      (Measure.pi fun _ : Fin (m + 2) => sphereProb (E := E'))
      (Measure.pi fun _ : Fin d => sphereProb (E := E)) := by
    have : IsProbabilityMeasure (sphereProb (E := E')) :=
      ConvexGeom.instIsProbabilityMeasure_sphereProb (volume : Measure E')
    have : IsProbabilityMeasure (sphereProb (E := E)) :=
      ConvexGeom.instIsProbabilityMeasure_sphereProb (volume : Measure E)
    have h1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin d => sphereProb (E := E')) eIdx
    have h2 := MeasureTheory.measurePreserving_pi (fun _ : Fin d => sphereProb (E := E'))
      (fun _ : Fin d => sphereProb (E := E))
      (fun _ => measurePreserving_sphereEquiv_sphereProb b.repr.symm)
    exact h2.comp h1
  have hLHS :
      ∫⁻ w : Fin d → Metric.sphere (0 : E) 1, f (fun i => (w i : E))
        ∂Measure.pi (fun _ : Fin d => sphereProb (E := E)) =
      ∫⁻ w : Fin (m + 2) → Metric.sphere (0 : E') 1, g w
        ∂Measure.pi (fun _ : Fin (m + 2) => sphereProb (E := E')) := by
    rw [← heL.lintegral_comp_emb eL.measurableEmbedding]
    refine lintegral_congr fun w => ?_
    rfl
  refine (hLHS.trans hbp).trans ?_
  -- Transfer outer `u`-integral
  have hU := measurePreserving_sphereEquiv_sphereProb b.repr.symm
  rw [← hU.lintegral_comp_emb (sphereEquiv b.repr.symm).toMeasurableEquiv.measurableEmbedding]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.mpr two_ne_zero))]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u' => ?_
  set u : Metric.sphere (0 : E) 1 := sphereEquiv b.repr.symm u'
  set H := (Submodule.span ℝ ({u.val} : Set E))ᗮ
  let φ : F' ≃ₗᵢ[ℝ] H := hyperplaneIso b u
  have : Nontrivial H := Module.finrank_pos_iff.mp (by
    rw [← φ.finrank_eq, finrank_euclideanSpace_fin]; omega)
  have : IsProbabilityMeasure (sphereProb (E := F')) :=
    ConvexGeom.instIsProbabilityMeasure_sphereProb (volume : Measure F')
  have : IsProbabilityMeasure (sphereProb (E := H)) :=
    ConvexGeom.instIsProbabilityMeasure_sphereProb (volume : Measure H)
  -- Equate the spherical area ratio factor
  have hcoef :
      ENNReal.ofReal (((volume : Measure F').toSphere.real Set.univ) ^ (m + 2) /
          (2 * ((volume : Measure E').toSphere.real Set.univ) ^ (m + 1))) =
        (2 : ℝ≥0∞)⁻¹ *
          ((volume : Measure H).toSphere Set.univ ^ d /
            (volume : Measure E).toSphere Set.univ ^ (d - 1)) := by
    rw [toSphere_univ_eq φ, toSphere_univ_eq b.repr.symm, ← hm1, ← hm2]
    have ha_pos : 0 < (volume : Measure E').toSphere.real Set.univ := by
      have : Nontrivial E' := Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
      have : IsProbabilityMeasure (sphereProb (E := E')) :=
        ConvexGeom.instIsProbabilityMeasure_sphereProb (volume : Measure E')
      have h1 : (sphereProb (E := E')) Set.univ = 1 := measure_univ
      have hne0 : (volume : Measure E').toSphere Set.univ ≠ 0 := fun h0 => by
        simp [sphereProb, h0] at h1
      exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    have ha_top : (volume : Measure E').toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
    have hb_top : (volume : Measure F').toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 * _),
      Measure.real, Measure.real,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hb_top, ENNReal.ofReal_toReal ha_top,
      div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      div_eq_mul_inv]
    ring
  rw [hcoef, mul_assoc ((d - 1).factorial : ℝ≥0∞), mul_left_comm ((d - 1).factorial : ℝ≥0∞),
    mul_assoc (2 : ℝ≥0∞)⁻¹]
  congr 1
  rw [mul_left_comm ((d - 1).factorial : ℝ≥0∞)]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  rw [← hm1, ← mul_assoc, mul_comm ((m + 1).factorial : ℝ≥0∞), mul_assoc]
  congr 1
  · congr 1; push_cast; rfl
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  -- Transfer inner `v`-integral
  let eV : (Fin (m + 2) → Metric.sphere (0 : F') 1) ≃ᵐ (Fin d → Metric.sphere (0 : H) 1) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => Metric.sphere (0 : F') 1) eIdx).trans
      (MeasurableEquiv.piCongrRight fun _ : Fin d => (sphereEquiv φ).toMeasurableEquiv)
  have heV : MeasurePreserving eV
      (Measure.pi fun _ : Fin (m + 2) => sphereProb (E := F'))
      (Measure.pi fun _ : Fin d => sphereProb (E := H)) :=
    (MeasureTheory.measurePreserving_pi (fun _ : Fin d => sphereProb (E := F'))
      (fun _ : Fin d => sphereProb (E := H))
      (fun _ => measurePreserving_sphereEquiv_sphereProb φ)).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin d => sphereProb (E := F')) eIdx)
  rw [← heV.lintegral_comp_emb eV.measurableEmbedding]
  refine lintegral_congr fun v => ?_
  have hvol : ((m + 1).factorial : ℝ≥0∞) *
      volume (convexHull ℝ (Set.range fun i => (eV v i : H))) =
      ENNReal.ofReal |(ConvexGeom.simplexEdgeMatrix fun i => (v i).val.ofLp).det| := by
    have hrange : Set.range (fun i => (eV v i : H)) =
        Set.range (fun j : Fin (m + 2) => φ (v j).val) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨eIdx.symm i, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨eIdx j, by change φ (v (eIdx.symm (eIdx j))).val = _; simp⟩
    rw [hrange, volume_convexHull_range_linearIsometryEquiv,
      ConvexGeom.volume_convexHull_simplex_euclideanSpace_matrix]
    have hpos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  have hpt : (fun i : Fin d =>
        p • u.val + Real.sqrt (1 - p ^ 2) • ((eV v i : H) : E)) =
      fun i => b.repr.symm (ConvexGeom.sphericalBPPoint u' p v (eIdx.symm i) : E') := by
    ext i
    have hcoe := ConvexGeom.sphericalBPPoint_coe_eq u' ⟨hp.1.le, hp.2.le⟩ v (eIdx.symm i)
    have hu' : b.repr u.val = u'.val := by simp [u, sphereEquiv]
    rw [hcoe]
    change p • b.repr.symm u'.val +
        Real.sqrt (1 - p ^ 2) •
          b.repr.symm (WithLp.toLp 2
            (ConvexGeom.hyperplaneEmbed (b.repr u.val).ofLp (v (eIdx.symm i)).val.ofLp)) =
      b.repr.symm (WithLp.toLp 2
        (p • u'.val.ofLp +
          ConvexGeom.hyperplaneEmbed u'.val.ofLp
            (Real.sqrt (1 - p ^ 2) • (v (eIdx.symm i)).val.ofLp)))
    have hsmul :
        Real.sqrt (1 - p ^ 2) •
          b.repr.symm (WithLp.toLp 2
            (ConvexGeom.hyperplaneEmbed (b.repr u.val).ofLp (v (eIdx.symm i)).val.ofLp)) =
        b.repr.symm (WithLp.toLp 2
          (ConvexGeom.hyperplaneEmbed u'.val.ofLp
            (Real.sqrt (1 - p ^ 2) • (v (eIdx.symm i)).val.ofLp))) := by
      have hlin := congrArg Subtype.val
        (φ.map_smul (Real.sqrt (1 - p ^ 2)) (v (eIdx.symm i)).val)
      rw [← hu']
      exact hlin.symm
    rw [hsmul, ← map_smul, ← map_add]
    congr 1
  rw [← mul_assoc, hvol, hpt]
  rfl

end ConvexGeomChallenge

end
