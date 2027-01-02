import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MonotoneNets
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.SpectralMeasure

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec ExpandedFA.SpectralMeasure
universe u v

/-- AN-10, Proposition 5.5. Spectral sets are Borel subsets of the actual spectrum. -/
def orderLimitsAndSpectralProjections : Prop :=
  MonotoneNets.Spec.vonNeumannSupremum.{u,v} ∧
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ a : Operator H, a ∈ M → IsSelfAdjoint a →
      (∃ E : ProjectionValuedMeasure (spectrum ℂ a) H, NormalPVM.Spec.Resolves a E) ∧
      ∀ E : ProjectionValuedMeasure (spectrum ℂ a) H, NormalPVM.Spec.Resolves a E →
        ∀ B, MeasurableSet B → E B ∈ M) ∧
  MonotoneNets.Spec.orthogonalSum.{u,v}

end IndexGeometry.AN10.C05.Spec
