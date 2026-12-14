import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ParallelTransport

/-! Statements of C01.04 for the canonical smooth bundles and compact-interval curves.
The parallel-field predicate uses actual within derivatives on each closed piece
of positive length, so at a corner the two derivatives are taken separately.
Uniqueness of ambient representatives is tested on the parameter interval. -/

namespace Geo0701.Specs.C0104

universe u v w

open P202Specs.Geometry.ParallelTransport

def parallelExistsUnique : Prop :=
  parallel_exists_uniqueType.{u, v, w}

/-- Transport evaluates the parallel field with the prescribed initial value. -/
def selectedFieldParallel : Prop :=
  selectedField_parallelType.{u, v, w}

def transportLinear : Prop :=
  transport_linearType.{u, v, w}

def transportComp : Prop :=
  transport_compType.{u, v, w}

def transportInverse : Prop :=
  transport_inverseType.{u, v, w}

def transportIsometry : Prop :=
  transport_isometryType.{u, v, w}

end Geo0701.Specs.C0104
