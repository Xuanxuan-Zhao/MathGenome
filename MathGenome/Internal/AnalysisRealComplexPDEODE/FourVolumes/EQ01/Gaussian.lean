import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Gaussian
import MathGenome.Internal.LinearPDE.P201.Heat.GaussianSemigroup

noncomputable section
namespace FourVolumes.EQ01.Gaussian

/-- The positive-time kernel on Euclidean space. -/
abbrev gaussianKernel : Spec.gaussianKernelType := P201.Heat.gaussianKernel

abbrev heatConvolution : Spec.heatConvolutionType := @P201.Heat.heatConvolution

/-- S(0) acts by identity, including on pointwise representatives. -/
abbrev heatFlow : Spec.heatFlowType := @P201.Heat.heatFlow

/-- The extension Γ vanishes at every nonpositive time. -/
abbrev causalKernel : Spec.causalKernelType := P201.Heat.causalKernel

abbrev spaceTimeCoordinates : Spec.spaceTimeCoordinatesType := Spec.spaceTimeCoordinates

/-- Time derivative in coordinate zero minus the spatial Laplacian. -/
abbrev distributionHeat : Spec.distributionHeatType := @Spec.distributionHeat

end FourVolumes.EQ01.Gaussian
