import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

/-! Shared real-tree predicate for the comparison, coarse geometry, and ultralimit chapters. -/

namespace Geo05

universe u

/-- A triangle whose sides are the arclength-preserving concatenations of three
legs meeting at a common branchpoint. -/
abbrev IsTripod {X : Type u} [MetricSpace X] (T : GeodesicTriangle X) : Prop :=
  TreeSpec.IsTripod T

/-- A geodesic metric space with unique segments and tripod triangles. -/
abbrev IsRealTree (X : Type u) [MetricSpace X] : Prop :=
  TreeSpec.IsRealTree X

end Geo05
