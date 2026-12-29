import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201Specs.Heat.GaussianSemigroup
import MathGenome.Internal.LinearPDE.P201Specs.Heat.DistributionRegularity

/-! EQ01-C04-06. The Gaussian formula and convolution are used for t > 0.
The flow acts on representatives and includes time zero. The causal kernel
uses (space, time) pairs, with time in coordinate zero before splitting. -/
noncomputable section
namespace FourVolumes.EQ01.Gaussian.Spec
open FourVolumes.EQ01.Spatial.Spec

abbrev gaussianKernelType := P201Specs.Heat.gaussianKernelType
abbrev gaussianKernel : gaussianKernelType := P201Specs.Heat.gaussianKernel

abbrev heatConvolutionType := P201Specs.Heat.heatConvolutionType
abbrev heatConvolution : heatConvolutionType := @P201Specs.Heat.heatConvolution

abbrev heatFlowType := P201Specs.Heat.heatFlowType
abbrev heatFlow : heatFlowType := @P201Specs.Heat.heatFlow

abbrev causalKernelType := P201Specs.Heat.causalKernelType
abbrev causalKernel : causalKernelType := P201Specs.Heat.causalKernel

abbrev spaceTimeCoordinatesType := (n : ℕ) → Space (n + 1) ≃L[ℝ] Space n × ℝ
abbrev spaceTimeCoordinates : spaceTimeCoordinatesType := P201Specs.Heat.spaceTimeCoordinates

abbrev distributionHeatType := {n : ℕ} → {Ω : Domain (n + 1)} →
  Distribution ℝ Ω → Distribution ℝ Ω
abbrev distributionHeat : distributionHeatType := @P201Specs.Heat.distributionHeat

end FourVolumes.EQ01.Gaussian.Spec
