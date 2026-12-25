import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_NormalGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_RelativeCap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_Duality

namespace JointGeometry.ZeroLocus

universe u v

/-- The transverse zero set is a closed embedded manifold with the given
bundle restricted to it as its smooth normal bundle. -/
theorem transverseZeroManifold : Specs.transverseZeroManifoldType.{u, v} :=
  JointGeometry.ZeroLocus_NormalGeometry.transverseZeroManifold

/-- The pushforward of the mod-two zero-set class is the Euler cap class. -/
theorem zeroLocusEulerDuality : Specs.zeroLocusEulerDualityType.{u, v} :=
  Duality.zeroLocusEulerDuality

/-- Forgetting relative support in the section pullback gives the Euler class. -/
theorem forgetSectionPullback : Specs.forgetSectionPullbackType.{u, v} :=
  RelativeCap.forgetSectionPullback

end JointGeometry.ZeroLocus
