import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerTriangles
import Mathlib.Tactic.Ring

/-! Equivalence of reverse squared-distance comparison and flat triangle comparison. -/

set_option autoImplicit false

open unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

@[inherit_doc KLowerTrianglesSpec.LowerTriangleComparison]
abbrev LowerTriangleComparison (X : Type u) [MetricSpace X] : Prop :=
  KLowerTrianglesSpec.LowerTriangleComparison X

-- The flat distance formula also holds for the zero-leg branches of the model.
private theorem flatSidePointDistance (o x y : X) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    KModels.sidePointDistance 0 (dist o x) (dist o y) (dist x y) u v =
      Real.sqrt ((u ^ 2 - u * v) * dist o x ^ 2 +
        (v ^ 2 - u * v) * dist o y ^ 2 + u * v * dist x y ^ 2) := by
  by_cases hx : o = x
  · subst x
    simp only [KModels.sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue,
      dist_self, ite_true]
    rw [show (u ^ 2 - u * v) * (0 : ℝ) ^ 2 + (v ^ 2 - u * v) * dist o y ^ 2 +
      u * v * dist o y ^ 2 = (v * dist o y) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hv dist_nonneg)]
  by_cases hy : o = y
  · subst y
    simp only [KModels.sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue,
      dist_self, ite_true, ite_eq_right (dist_ne_zero.mpr hx), dist_comm x o]
    rw [show (u ^ 2 - u * v) * dist o x ^ 2 + (v ^ 2 - u * v) * (0 : ℝ) ^ 2 +
      u * v * dist o x ^ 2 = (u * dist o x) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hu dist_nonneg)]
  · simp only [KModels.sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue,
      ite_eq_right (dist_ne_zero.mpr hx), ite_eq_right (dist_ne_zero.mpr hy), ite_true]

private theorem lowerTriangleComparison_of_reverseSquaredDistanceComparison
    (h : ReverseSquaredDistanceComparison X) : LowerTriangleComparison X := by
  have adjacent (T : GeodesicTriangle X) (i : Fin 3) (s t : I) :
      modelSideDistance 0 T.v i (i + 1) s t ≤
        dist ((T.side i).val s) ((T.side (i + 1)).val t) := by
    let x := T.v i
    let o := T.v (i + 1)
    let y := T.v (i + 1 + 1)
    let p : GeodesicSegment x o := T.side i
    let q : GeodesicSegment o y := T.side (i + 1)
    let a := p.val s
    rw [modelSideDistance_next]
    change KModels.sidePointDistance 0 (dist o x) (dist o y) (dist x y)
      (1 - (s : ℝ)) (t : ℝ) ≤ dist a (q.val t)
    rw [flatSidePointDistance o x y _ _ (sub_nonneg.mpr s.property.2) t.property.1,
      Real.sqrt_le_left dist_nonneg]
    have ha := h y p s
    have hb := h a q t
    change (1 - (s : ℝ)) * dist y x ^ 2 + (s : ℝ) * dist y o ^ 2 -
      (s : ℝ) * (1 - (s : ℝ)) * dist x o ^ 2 ≤ dist y a ^ 2 at ha
    change (1 - (t : ℝ)) * dist a o ^ 2 + (t : ℝ) * dist a y ^ 2 -
      (t : ℝ) * (1 - (t : ℝ)) * dist o y ^ 2 ≤ dist a (q.val t) ^ 2 at hb
    rw [dist_comm y x, dist_comm y o, dist_comm x o, dist_comm y a] at ha
    have hao : dist a o = (1 - (s : ℝ)) * dist o x := by
      change dist (p.val s) o = _
      rw [SegmentLaws.dist_target, dist_comm x o]
    rw [hao] at hb
    calc
      _ = (1 - (t : ℝ)) * ((1 - (s : ℝ)) * dist o x) ^ 2 +
          (t : ℝ) * ((1 - (s : ℝ)) * dist x y ^ 2 + (s : ℝ) * dist o y ^ 2 -
            (s : ℝ) * (1 - (s : ℝ)) * dist o x ^ 2) -
          (t : ℝ) * (1 - (t : ℝ)) * dist o y ^ 2 := by ring
      _ ≤ _ := (sub_le_sub_right
        (add_le_add_right (mul_le_mul_of_nonneg_left ha t.property.1) _) _).trans hb
  intro T i j s t
  have cyclic : ∀ i j : Fin 3, i = j ∨ i + 1 = j ∨ j + 1 = i := by decide
  rcases cyclic i j with hij | hij | hij
  · subst j
    exact (dist_sameSide 0 T i s t).ge
  · subst j
    exact adjacent T i s t
  · subst i
    change modelSideDistance 0 T.v (j + 1) j s t ≤ _
    rw [modelSideDistance_comm, dist_comm]
    exact adjacent T j t s

private theorem reverseSquaredDistanceComparison_of_lowerTriangleComparison
    (hX : Geodesic X) (h : LowerTriangleComparison X) :
    ReverseSquaredDistanceComparison X := by
  intro z a b p t
  have hex := SegmentLaws.geodesic_iff_normalized.mp hX
  obtain ⟨q⟩ := hex b z
  obtain ⟨r⟩ := hex z a
  let v : Fin 3 → X := Fin.cases a (Fin.cases b (fun _ => z))
  let T : GeodesicTriangle X :=
    { v := v
      side := fun i => Fin.cases (motive := fun j => GeodesicSegment (v j) (v (j + 1)))
        p (fun j => Fin.cases (motive := fun k =>
          GeodesicSegment (v k.succ) (v (k.succ + 1))) q (Fin.cases (motive := fun l =>
            GeodesicSegment (v l.succ.succ) (v (l.succ.succ + 1))) r (fun k => k.elim0)) j) i }
  have hmodel := h T 0 (0 + 1) t 1
  change modelSideDistance 0 T.v 0 (0 + 1) t 1 ≤ _ at hmodel
  rw [modelSideDistance_next] at hmodel
  change KModels.sidePointDistance 0 (dist b a) (dist b z) (dist a z)
    (1 - (t : ℝ)) ((1 : I) : ℝ) ≤ dist (p.val t) (q.val 1) at hmodel
  rw [q.val.target, dist_comm (p.val t) z] at hmodel
  change KModels.sidePointDistance 0 (dist b a) (dist b z) (dist a z)
    (1 - (t : ℝ)) 1 ≤ dist z (p.val t) at hmodel
  rw [flatSidePointDistance b a z _ _ (sub_nonneg.mpr t.property.2) zero_le_one,
    Real.sqrt_le_left dist_nonneg, dist_comm b a, dist_comm b z, dist_comm a z] at hmodel
  convert hmodel using 1
  ring

/-- On a geodesic space the vertex-to-side squared comparison is equivalent
to comparison between any pair of points on the sides of a geodesic triangle. -/
theorem reverseSquaredDistanceComparison_iff_lowerTriangleComparison (hX : Geodesic X) :
    ReverseSquaredDistanceComparison X ↔ LowerTriangleComparison X :=
  ⟨lowerTriangleComparison_of_reverseSquaredDistanceComparison,
    reverseSquaredDistanceComparison_of_lowerTriangleComparison hX⟩

end Geo05
