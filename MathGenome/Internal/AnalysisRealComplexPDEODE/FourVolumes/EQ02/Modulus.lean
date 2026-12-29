import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus

/-! Transparent aliases for the shared comparison hypotheses of EQ02-D01. -/

noncomputable section
namespace FourVolumes.EQ02.Modulus

abbrev OsgoodModulus := @FourVolumes.EQ02.OsgoodModulus
abbrev NonnegLocallyIntegrableOn := @FourVolumes.EQ02.NonnegLocallyIntegrableOn
abbrev AEStateModulusBound := @FourVolumes.EQ02.AEStateModulusBound
abbrev LocalOsgoodBound := @FourVolumes.EQ02.LocalOsgoodBound
abbrev PointwiseStateModulusBound := @FourVolumes.EQ02.PointwiseStateModulusBound
abbrev StrictErrorBarrier := @FourVolumes.EQ02.StrictErrorBarrier
abbrev HasErrorBarriers := @FourVolumes.EQ02.HasErrorBarriers

end FourVolumes.EQ02.Modulus
