import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.WeakCompactSequentialDensity

namespace JointAnalysis.AN07.C06_05

open ExpandedFA.P1
universe u v

-- Both results use the evaluation pairing on the original continuous dual,
-- definitionally the weak topology identified in WeakModels.weak.
theorem relativeEquivalences : Spec.relativeEquivalences.{u,v} :=
  EberleinSmulian.relative_equivalences

theorem sequentialDensity : Spec.sequentialDensity.{u,v} :=
  WeakCompactSequentialDensity.sequential_density

end JointAnalysis.AN07.C06_05
