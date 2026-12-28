import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces

open TopologicalSpace D12Complex.Surfaces
namespace Specs.FourVolumeAnalysis.AN04
universe u v

def coveringTopology_type : Prop :=
  ∀ {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    [ConnectedSpace E] (_ : RiemannSurface X) {p : E → X},
    P202Specs.Topology.Covering p → T2Space E ∧ SecondCountableTopology E

end Specs.FourVolumeAnalysis.AN04
