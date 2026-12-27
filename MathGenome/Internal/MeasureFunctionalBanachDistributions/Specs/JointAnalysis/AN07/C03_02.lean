import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.TvsQuotient

/-! AN07-C03-02. The six clauses use the translation uniformity and the
induced and quotient topologies. Only the Fréchet clauses use real convexity. -/

namespace JointAnalysis.AN07.C03_02Spec

universe u v

def CompleteSubspaceClosed : Prop := ExpandedFA.P1.TvsQuotientSpec.CompleteSubspaceClosed.{u, v}
def ClosedSubspaceComplete : Prop := ExpandedFA.P1.TvsQuotientSpec.ClosedSubspaceComplete.{u, v}
def ClosedSubspaceFSpace : Prop := ExpandedFA.P1.TvsQuotientSpec.ClosedSubspaceFSpace.{u, v}
def ClosedQuotientFSpace : Prop := ExpandedFA.P1.TvsQuotientSpec.ClosedQuotientFSpace.{u, v}
def ClosedSubspaceFrechet : Prop := ExpandedFA.P1.TvsQuotientSpec.ClosedSubspaceFrechet.{u, v}
def ClosedQuotientFrechet : Prop := ExpandedFA.P1.TvsQuotientSpec.ClosedQuotientFrechet.{u, v}

end JointAnalysis.AN07.C03_02Spec
