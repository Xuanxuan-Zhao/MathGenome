import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum

universe u v

namespace JointGeometry.CellularSpectrum.AttachingBoundary.Specs.Expected

/-- The signed comparison between the ordinary cellular differential of a CW
stage and the boundary induced by the assembled skeletal sequences. -/
def stageCellularAssembly : Prop :=
  JointGeometry.CellularSpectrum.Specs.Expected.stageCellularAssembly.{u,v}

end JointGeometry.CellularSpectrum.AttachingBoundary.Specs.Expected
