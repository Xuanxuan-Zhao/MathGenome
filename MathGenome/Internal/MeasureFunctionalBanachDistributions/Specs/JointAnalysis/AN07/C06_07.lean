import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.KreinSmulian

namespace JointAnalysis.AN07.C06_07.Spec

open ExpandedFA.P1.KreinSmulian.Spec
universe u v

/-- Ambient weak-star closedness tested on all positive-radius closed dual balls. -/
def convex : Prop := ConvexClosedCriterion.{u,v}

/-- The closed unit ball suffices for a scalar-linear subspace. -/
def subspace : Prop := SubspaceClosedCriterion.{u,v}

/-- Sequential closedness in the weak-star dual for a separable Banach predual. -/
def sequential : Prop := SequentialClosedCriterion.{u,v}

end JointAnalysis.AN07.C06_07.Spec
