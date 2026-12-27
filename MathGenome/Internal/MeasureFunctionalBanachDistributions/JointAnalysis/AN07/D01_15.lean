import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_15
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.RapidLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductLines

namespace JointAnalysis.AN07.D01_15

theorem rapidNuclearFrechet : Spec.RapidNuclearFrechet :=
  ⟨RapidSequences.representation, RapidSequences.frechet, RapidLinks.nuclear⟩

theorem scalarProductNuclear : Spec.ScalarProductNuclear :=
  ProductLines.nuclearProduct

end JointAnalysis.AN07.D01_15
