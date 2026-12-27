import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.WeakCompactSequentialDensity

namespace JointAnalysis.AN07.C06_05.Spec

open ExpandedFA.P1
universe u v

/-- Compact weak closure iff every sequence admits a weakly convergent
subsequence in E, iff every sequence clusters in E along the tail filter. -/
def relativeEquivalences : Prop :=
  EberleinSmulian.Spec.RelativeEquivalences.{u,v}

/-- Under compactness of the weak closure, each of its points is a weak
limit of a sequence taking all its values in the original set. -/
def sequentialDensity : Prop :=
  WeakCompactSequentialDensity.Spec.SequentialDensity.{u,v}

end JointAnalysis.AN07.C06_05.Spec
