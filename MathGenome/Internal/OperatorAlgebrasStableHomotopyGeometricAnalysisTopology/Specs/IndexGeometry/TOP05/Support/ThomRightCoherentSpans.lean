import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDerived

open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def rightCoherentSpansSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance),
    let C := construction F M w
    ∃ (d : Interchange.Concrete M C.day C.exhaustion C.ordered)
      (g : OrderedSmash.Geometry F M C.exhaustion C.charts C.ordered),
      ∀ P : Base B,
        realize.map (FilteredTrace.right.test { C with interchange := d, geometry := g } w P) =
          orthQ.map (total.map (FilteredTrace.right.includePoint C P))

end IndexGeometry.TOP05.ThomFunctor.Exterior
