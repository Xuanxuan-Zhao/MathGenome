import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.CuspExample

open D12Complex.CuspExample

/-- R057-D12-238, continuity for the topology inherited from the ambient product. -/
def Specs.NotesR057.D12.U238.inverseParameter_continuousOn_type : Prop :=
  ContinuousOn inverseParameter affineCusp
