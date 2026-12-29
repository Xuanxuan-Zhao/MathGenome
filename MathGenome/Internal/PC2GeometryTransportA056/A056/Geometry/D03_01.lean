import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPlanarTriangulate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPlanarAngles

namespace A056.Geometry

theorem planarTriangulations :
  ∀ {P : Set (E 2)}, P.Finite → ¬ Collinear ℝ P →
    (∃ C, IsTriangulation C (convexHull ℝ P) ∧ complexVertices C = P) ∧
    ∀ C, IsTriangulation C (convexHull ℝ P) → complexVertices C = P →
      let n := P.ncard
      let h := (P ∩ frontier (convexHull ℝ P)).ncard
      let e := complexFaceCount C 1
      let f := complexFaceCount C 2
      e + h + 3 = 3 * n ∧ f + h + 2 = 2 * n ∧ n + f = e + 1 := by
  intro P hp hnc
  refine ⟨Stellar.triangulate hp, ?_⟩
  intro C ht hv n h e f
  have hc := convex_convexHull ℝ P
  have hi : (interior (convexHull ℝ P)).Nonempty := by
    apply (Planar.dim_full hc).mpr
    rw [affineDim, affineSpan_convexHull, direction_affineSpan]
    rw [collinear_iff_finrank_le_one] at hnc
    have upper := (vectorSpan ℝ P).finrank_le
    rw [finrank_euclideanSpace_fin] at upper
    exact le_antisymm upper (Nat.lt_of_not_ge hnc)
  have counts := Planar.counts ht hc hi
  rw [hv] at counts
  obtain ⟨_, sides, angles⟩ := counts
  change 3 * f + h = 2 * e at sides
  change (f : ℝ) * Real.pi =
    2 * ((n : ℝ) - h) * Real.pi + ((h : ℝ) - 2) * Real.pi at angles
  have triangles : f + h + 2 = 2 * n := by
    have r : (f : ℝ) + h + 2 = 2 * n := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      linarith only [angles]
    exact_mod_cast r
  omega

end A056.Geometry
