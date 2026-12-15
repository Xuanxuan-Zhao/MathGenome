import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison

set_option autoImplicit false

namespace Geo05.KEuclidean

/-- Euclidean space is CAT(0) in every dimension, including zero. -/
theorem euclidean_cat0 (n : ℕ) : CAT 0 (EuclideanSpace ℝ (Fin n)) :=
  ((KFlatBridge.cat0_iff _).mp (LinearAlgebraicGroups.Geometry.euclidean_cat0 n)).2

end Geo05.KEuclidean
