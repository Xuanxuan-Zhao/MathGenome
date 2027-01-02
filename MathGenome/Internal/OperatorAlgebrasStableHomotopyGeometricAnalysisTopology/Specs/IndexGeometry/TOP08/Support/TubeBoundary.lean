import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeModels

namespace IndexGeometry.TOP08.TubeBoundarySpec
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec TubeModelsSpec
open P202.Cellular SimpleSpec Subdivision

/-- The target expansion transports the original boundary condition to g.
Allow any smooth source triangulation for that condition. -/
def boundary : Prop :=
  ∀ {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    (Q B : Subcomplex Y) (b : Y) (g : C(N,Y)) (T : Models A Q B b g)
    (P : SmoothPair N (bd N)),
    (letI := P.cw
     SimpleOn P.sub B g) →
    letI := A.pair.cw
    SimpleMaps.torsion T.data.l.chain 0

end IndexGeometry.TOP08.TubeBoundarySpec
