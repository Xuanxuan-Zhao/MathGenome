import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SheetCount

open D12Complex.Surfaces FourVolumeAnalysis.AN04 P202Specs.Topology
namespace Specs.FourVolumeAnalysis.AN04
universe u v

def liftAtlas_type : Prop :=
  ∀ {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    [ConnectedSpace E] (R : RiemannSurface X) {p : E → X},
    Covering p → ∃ S : RiemannSurface E, HolomorphicCovering S R p ∧
      ∀ T : RiemannSurface E, HolomorphicCovering T R p →
        maximalAtlas S.atlas = maximalAtlas T.atlas

end Specs.FourVolumeAnalysis.AN04
