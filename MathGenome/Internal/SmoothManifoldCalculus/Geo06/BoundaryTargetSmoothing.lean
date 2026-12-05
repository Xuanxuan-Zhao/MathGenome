import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryTargetSmoothing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.SmoothingHomotopies

/-! The homotopy smoothing clauses of GEO-06 D04.01. -/

set_option autoImplicit false

namespace Geo06.BoundaryTargetSmoothing

open Specs.Geo06.BoundaryTargetSmoothing

universe u v

theorem continuous_map_homotopic_smooth : continuous_map_homotopic_smoothType.{u, v} :=
  @SmoothManifolds.SmoothingHomotopies.continuous_map_homotopic_smooth

theorem continuous_homotopy_smoothing : continuous_homotopy_smoothingType.{u, v} :=
  @SmoothManifolds.SmoothingHomotopies.continuous_homotopy_smoothing

end Geo06.BoundaryTargetSmoothing
