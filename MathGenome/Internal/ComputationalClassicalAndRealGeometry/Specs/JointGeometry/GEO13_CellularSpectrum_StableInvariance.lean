import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum

universe u v

namespace JointGeometry.CellularSpectrum.StableInvariance.Specs

/-- The parent comparison for the actual stabilized singular homology map. -/
def stableInvariance : Prop :=
  JointGeometry.CellularSpectrum.Specs.Expected.stableInvariance.{u, v}

end JointGeometry.CellularSpectrum.StableInvariance.Specs
