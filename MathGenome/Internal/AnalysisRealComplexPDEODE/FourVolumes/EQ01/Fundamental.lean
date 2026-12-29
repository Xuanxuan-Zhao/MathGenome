import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial

/-! Whole-space operators and the proper convolution relation of EQ01-C04-01. -/
noncomputable section
namespace FourVolumes.EQ01.Fundamental

abbrev WholeDist : Spec.WholeDistType := @Spec.WholeDist
abbrev Operator : Spec.OperatorType := @Spec.Operator
abbrev deltaZero : Spec.deltaZeroType := @Spec.deltaZero
abbrev IsFundamentalSolution : Spec.IsFundamentalSolutionType := @Spec.IsFundamentalSolution
abbrev ProperAddition : Spec.ProperAdditionType := @Spec.ProperAddition
abbrev IsProperConvolution : Spec.IsProperConvolutionType := @Spec.IsProperConvolution

end FourVolumes.EQ01.Fundamental
