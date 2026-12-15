import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.Projection

/-! Convex projection in CAT(0) spaces, with completeness required only on the subset. -/

set_option autoImplicit false

namespace Geo05.KProjection

open LinearAlgebraicGroups.Geometry (CAT0 IsNearestPoint)

universe u

variable {X : Type u} [MetricSpace X] {C : Set X}

/-- The canonical nearest-point map, with its usual MathGenome definition. -/
noncomputable abbrev nearestPoint (C : Set X) (x : X) : X :=
  LinearAlgebraicGroups.Geometry.nearestPoint C x

private theorem cat0_of_nonempty_subset (hX : CAT 0 X) (hne : C.Nonempty) :
    CAT0 X := by
  obtain ⟨x, _⟩ := hne
  exact (KFlatBridge.cat0_iff X).mpr ⟨⟨x⟩, hX⟩

/-- Every point has a unique nearest point in the complete convex subset. -/
theorem existsUnique_nearestPoint (hX : CAT 0 X) [CompleteSpace C]
    (hne : C.Nonempty) (hC : GeodesicConvex C) (x : X) :
    ∃! p, IsNearestPoint C x p :=
  (cat0_of_nonempty_subset hX hne).existsUnique_nearestPoint hne hC x

/-- The chosen projection lies in the subset and minimizes distance to the input. -/
theorem isNearestPoint_nearestPoint (hX : CAT 0 X) [CompleteSpace C]
    (hne : C.Nonempty) (hC : GeodesicConvex C) (x : X) :
    IsNearestPoint C x (nearestPoint C x) :=
  (cat0_of_nonempty_subset hX hne).isNearestPoint_nearestPoint hne hC x

/-- The Pythagorean inequality for the nearest-point projection. -/
theorem dist_sq_add_dist_nearestPoint_sq_le (hX : CAT 0 X) [CompleteSpace C]
    (hne : C.Nonempty) (hC : GeodesicConvex C) (x : X) {q : X} (hq : q ∈ C) :
    dist x (nearestPoint C x) ^ 2 + dist (nearestPoint C x) q ^ 2 ≤ dist x q ^ 2 :=
  (cat0_of_nonempty_subset hX hne).dist_sq_add_dist_nearestPoint_sq_le hne hC x hq

/-- The nearest-point projection is 1-Lipschitz. -/
theorem lipschitzWith_nearestPoint (hX : CAT 0 X) [CompleteSpace C]
    (hne : C.Nonempty) (hC : GeodesicConvex C) :
    LipschitzWith 1 (nearestPoint C) :=
  (cat0_of_nonempty_subset hX hne).lipschitzWith_nearestPoint hne hC

end Geo05.KProjection
