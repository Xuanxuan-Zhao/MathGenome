import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves

/-! Transparent aliases for the shared absolute continuity and solution predicates. -/

noncomputable section
namespace FourVolumes.EQ02.ACCurves

abbrev LocallyACOn := @FourVolumes.EQ02.LocallyACOn
abbrev TimeAEMeasurable := @FourVolumes.EQ02.TimeAEMeasurable
abbrev AEForAllStates := @FourVolumes.EQ02.AEForAllStates
abbrev ACSolution := @FourVolumes.EQ02.ACSolution
abbrev ACIVP := @FourVolumes.EQ02.ACIVP
abbrev MaximalACSolution := @FourVolumes.EQ02.MaximalACSolution

end FourVolumes.EQ02.ACCurves
