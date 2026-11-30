/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/
module

public import ConvexGeom.Spherical.Trigonometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Spherical triangles in three dimensions

The Gram determinant of three unit vectors on the two-sphere is the square of their scalar
triple product.
-/

open scoped Matrix

namespace ConvexGeom

public section

/-- In three dimensions, the Gram determinant of the vertices of a spherical triangle equals
the square of their scalar triple product. -/
theorem gramDet3_eq_sq_triple_product {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    gramDet3 u v w = (u.ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![u.ofLp, v.ofLp, w.ofLp]
  have hrow (i : Fin 3) : ((![u, v, w] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i).ofLp = M i := by
    fin_cases i <;> rfl
  have hgram : Matrix.gram ℝ ![u, v, w] = M * Mᵀ := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, hrow i, hrow j,
      Matrix.mul_apply]
    simp [dotProduct, mul_comm]
  rw [gramDet3_eq_det_gram hu hv hw, hgram, triple_product_eq_det, Matrix.det_mul,
    Matrix.det_transpose, pow_two]

end

end ConvexGeom
