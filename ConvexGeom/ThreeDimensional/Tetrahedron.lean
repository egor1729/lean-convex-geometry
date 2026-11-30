/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Polytope.SimplexVolume
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Volume of a tetrahedron

The simplex volume formula in `EuclideanSpace ℝ (Fin 3)` expressed through Mathlib's
scalar triple product.
-/

open MeasureTheory
open scoped Matrix

namespace ConvexGeom

public section

/-- The volume of a tetrahedron is one sixth of the absolute scalar triple product of its
edge vectors at any vertex. -/
theorem volume_convexHull_tetrahedron (a b c d : EuclideanSpace ℝ (Fin 3)) :
    volume (convexHull ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 3)))) =
      ENNReal.ofReal (|(b - a).ofLp ⬝ᵥ ((c - a).ofLp ⨯₃ (d - a).ofLp)| / 6) := by
  let v : Fin (3 + 1) → EuclideanSpace ℝ (Fin 3) := ![a, b, c, d]
  have hv : Set.range v = {a, b, c, d} := by
    ext x
    simp [v, or_comm, or_left_comm]
  have hM : (simplexEdgeMatrix (fun i => (v i).ofLp)).transpose =
      ![(b - a).ofLp, (c - a).ofLp, (d - a).ofLp] := by
    ext i j
    fin_cases i <;> rfl
  rw [← hv, volume_convexHull_simplex_euclideanSpace_matrix, ← Matrix.det_transpose, hM,
    ← triple_product_eq_det]
  norm_num

/-- The real-valued volume formula for a tetrahedron. -/
theorem volume_real_convexHull_tetrahedron (a b c d : EuclideanSpace ℝ (Fin 3)) :
    volume.real (convexHull ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 3)))) =
      |(b - a).ofLp ⬝ᵥ ((c - a).ofLp ⨯₃ (d - a).ofLp)| / 6 := by
  rw [measureReal_def, volume_convexHull_tetrahedron, ENNReal.toReal_ofReal (by positivity)]

end

end ConvexGeom
