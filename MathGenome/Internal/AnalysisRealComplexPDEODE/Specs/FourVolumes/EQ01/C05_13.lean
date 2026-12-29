import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.EllipticOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ParabolicOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HarmonicMaximum
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.StrongExtrema

namespace FourVolumes.EQ01.C05_13.Spec

/-- EQ01-C05-13. The heat comparison uses a positive real final time.
In the caloric maximum principle positivity follows from 0 < t₀ ≤ T.
The last clause gives the exterior-pole example for every 0 < t₀ < T. -/
def weakComparisonAndStrongMaximum : Prop :=
  EllipticOrder.Spec.comparison ∧
  ParabolicOrder.Spec.comparison ∧
  HarmonicMaximum.Spec.strongMaximum ∧
  StrongExtrema.Spec.componentMaximum ∧
  StrongExtrema.Spec.sharpness

end FourVolumes.EQ01.C05_13.Spec
