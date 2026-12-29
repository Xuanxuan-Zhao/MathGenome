import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

noncomputable section
open ExpandedFA ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumes.EQ01.Evolution
abbrev Generator := @Expected.GeneratorValue
abbrev graphNorm := @Expected.graphNormValue
abbrev mildSolution := @Expected.mildSolutionValue
abbrev IsMildSolution := @Expected.IsMildSolutionValue
abbrev IsClassicalSolution := @Expected.IsClassicalSolutionValue
abbrev IsIntegratedSolution := @Expected.IsIntegratedSolutionValue
end FourVolumes.EQ01.Evolution
