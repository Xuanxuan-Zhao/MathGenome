import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare

/-! CAT(0) criteria on geodesic metric spaces, including the empty space. -/

set_option autoImplicit false

namespace Geo05.KCatCriterion

universe u

variable {X : Type u} [MetricSpace X]

open LinearAlgebraicGroups.Geometry (IsGeodesicSpace)

private theorem cat_zero_of_not_nonempty (h : ¬ Nonempty X) : CAT 0 X :=
  ⟨fun x _ _ => (h ⟨x⟩).elim, fun T _ => (h ⟨T.v 0⟩).elim⟩

/-- Every CAT(0) space is geodesic, since the comparison radius is infinite. -/
theorem geodesic_of_cat_zero (h : CAT 0 X) : Geodesic X := by
  have hD : Specs.Geo05.KModels.DValue 0 = ⊤ := ite_eq_right (lt_irrefl (0 : ℝ))
  apply geodesic_iff_normalized.mpr
  intro x y
  exact h.1 x y (by simp [hD])

/-- The squared-distance inequality characterizes CAT(0) on geodesic spaces. -/
theorem cat_zero_iff_squaredDistanceComparison (hg : Geodesic X) :
    CAT 0 X ↔ SquaredDistanceComparison X := by
  by_cases h : Nonempty X
  · have hgeo : IsGeodesicSpace X := ⟨h, geodesic_iff_normalized.mp hg⟩
    calc
      CAT 0 X ↔ LinearAlgebraicGroups.Geometry.CAT0 X :=
        ⟨fun hcat => (KFlatBridge.cat0_iff X).mpr ⟨h, hcat⟩,
          fun hcat => ((KFlatBridge.cat0_iff X).mp hcat).2⟩
      _ ↔ SquaredDistanceComparison X :=
        LinearAlgebraicGroups.Geometry.cat0_iff_squaredDistanceComparison hgeo
  · exact ⟨fun _ z => (h ⟨z⟩).elim, fun _ => cat_zero_of_not_nonempty h⟩

/-- On a geodesic space the midpoint inequality alone characterizes CAT(0). -/
theorem cat_zero_iff_midpointComparison (hg : Geodesic X) :
    CAT 0 X ↔ MidpointComparison X := by
  by_cases h : Nonempty X
  · have hgeo : IsGeodesicSpace X := ⟨h, geodesic_iff_normalized.mp hg⟩
    calc
      CAT 0 X ↔ LinearAlgebraicGroups.Geometry.CAT0 X :=
        ⟨fun hcat => (KFlatBridge.cat0_iff X).mpr ⟨h, hcat⟩,
          fun hcat => ((KFlatBridge.cat0_iff X).mp hcat).2⟩
      _ ↔ MidpointComparison X :=
        LinearAlgebraicGroups.Geometry.cat0_iff_midpointComparison hgeo
  · exact ⟨fun _ z => (h ⟨z⟩).elim, fun _ => cat_zero_of_not_nonempty h⟩

/-- CAT(0) implies the squared-distance inequality along every segment. -/
theorem squaredDistanceComparison_of_cat_zero (h : CAT 0 X) :
    SquaredDistanceComparison X :=
  (cat_zero_iff_squaredDistanceComparison (geodesic_of_cat_zero h)).mp h

end Geo05.KCatCriterion
