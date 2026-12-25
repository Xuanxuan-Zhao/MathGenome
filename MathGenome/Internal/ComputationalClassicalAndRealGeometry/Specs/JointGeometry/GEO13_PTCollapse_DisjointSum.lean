import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse

namespace JointGeometry.PTCollapse.DisjointSum.Specs

/-- Geometric bordism invariance implies additivity of the Pontryagin–Thom class
under disjoint union, with the same stabilization maps and realizations. -/
def additivity_of_bordismInvarianceType : Prop :=
  JointGeometry.PTCollapse.Specs.bordismInvarianceType →
    JointGeometry.PTCollapse.Specs.additivityType

end JointGeometry.PTCollapse.DisjointSum.Specs
