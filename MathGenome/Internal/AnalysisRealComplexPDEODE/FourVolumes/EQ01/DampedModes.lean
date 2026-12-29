import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedModes

namespace FourVolumes.EQ01

/-- The displacement multiplier for the initial position in EQ01-D03-09. -/
noncomputable def F₀ (z r : ℝ) : ℝ := dampedF₀ z r

/-- The displacement multiplier for the rescaled initial velocity in EQ01-D03-09. -/
noncomputable def F₁ (z r : ℝ) : ℝ := dampedF₁ z r

end FourVolumes.EQ01
