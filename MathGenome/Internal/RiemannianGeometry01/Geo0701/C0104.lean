import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0104
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ParallelTransport

namespace Geo0701.C0104

universe u v w

theorem parallel_exists_unique : Specs.C0104.parallelExistsUnique.{u, v, w} :=
  P202.Geometry.ParallelTransport.parallel_exists_unique.{u, v, w}

theorem selectedField_parallel : Specs.C0104.selectedFieldParallel.{u, v, w} :=
  P202.Geometry.ParallelTransport.selectedField_parallel.{u, v, w}

theorem transport_linear : Specs.C0104.transportLinear.{u, v, w} :=
  P202.Geometry.ParallelTransport.transport_linear.{u, v, w}

theorem transport_comp : Specs.C0104.transportComp.{u, v, w} :=
  P202.Geometry.ParallelTransport.transport_comp.{u, v, w}

theorem transport_inverse : Specs.C0104.transportInverse.{u, v, w} :=
  P202.Geometry.ParallelTransport.transport_inverse.{u, v, w}

theorem transport_isometry : Specs.C0104.transportIsometry.{u, v, w} :=
  P202.Geometry.ParallelTransport.transport_isometry.{u, v, w}

end Geo0701.C0104
