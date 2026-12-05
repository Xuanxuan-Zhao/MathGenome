import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EuclideanSard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard

namespace Geo06

/-- Smooth Euclidean Sard on an arbitrary open set, in every source and target dimension. -/
theorem euclidean_sard : EuclideanSardSpecs.smoothSard :=
  SmoothManifolds.Ch04.euclidean_sard

end Geo06
