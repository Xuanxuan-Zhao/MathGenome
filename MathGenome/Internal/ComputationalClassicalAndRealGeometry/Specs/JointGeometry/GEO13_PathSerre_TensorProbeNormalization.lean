import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorRowComparison

universe u

namespace JointGeometry.PathSerre.TensorProbeSpecs

/-- The additive comparison on the skeletal quotient pages, with the disk and
loop evaluations and the quotient class realized by a single first-page cycle. -/
def ProbeNormalizedSecondPage : Prop :=
  TensorRowSpecs.RowComparison.{u, 0} → TensorSpecs.Expected.additiveSecondPage.{u}

end JointGeometry.PathSerre.TensorProbeSpecs
