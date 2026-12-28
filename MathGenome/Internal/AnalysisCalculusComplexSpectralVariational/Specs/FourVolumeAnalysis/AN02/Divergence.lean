import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GaussDivergenceTheorem

namespace Specs.FourVolumeAnalysis.AN02.Divergence

/-- Gauss for ambient dimension d+1. The density integral of the outward
normal flux exists and has value the region integral of the divergence. -/
def gauss : Prop := Specs.D04.C12.GaussDivergenceTheorem.gaussType

/-- In dimension one the finite sum uses the outward normal at each point. -/
def gauss_endpoints : Prop := Specs.D04.C12.GaussDivergenceTheorem.gauss_endpointsType

end Specs.FourVolumeAnalysis.AN02.Divergence
