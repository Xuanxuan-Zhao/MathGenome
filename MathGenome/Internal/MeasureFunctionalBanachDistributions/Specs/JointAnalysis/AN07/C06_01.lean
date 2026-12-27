import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.Alaoglu

namespace JointAnalysis.AN07.C06_01.Spec

open ExpandedFA.P1.Alaoglu.Spec
universe u v

/-- Polar in the continuous dual with its evaluation topology. -/
def compactPolar : Prop := NeighborhoodPolarCompactness.{u,v}

/-- One zero neighborhood works simultaneously for the whole family. -/
def commonPolar : Prop := EquicontinuousPolarContainment.{u,v}

/-- No completeness assumption on the normed predual. -/
def compactDualBall : Prop := UnitBallCompactness.{u,v}

end JointAnalysis.AN07.C06_01.Spec
