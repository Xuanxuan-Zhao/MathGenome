import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.BoundaryCharts

open P201 P201Specs.Trace
namespace FourVolumes.EQ01.RoughDirichletData.Spec

def roughData : Prop :=
  ∃ D : Domain 2, Bornology.IsBounded (D : Set (Space 2)) ∧
    HasCkBoundary D ⊤ ∧ ∃ (hD : IsBoundedLipschitzOpen D) (g : BoundaryL2 D),
      ∀ b : Hhalf D hD, inclusion D hD b ≠ g

end FourVolumes.EQ01.RoughDirichletData.Spec
