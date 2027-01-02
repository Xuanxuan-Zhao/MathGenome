import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding

open scoped Manifold Topology
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.Surgery.Rounding

def orientationType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A : Datum M p q) (G : Germs A),
    (∀ z, 0 < z.2.val → G.radial z ∉ range A.a) →
    (∀ z, G.radial z ∈ M.model.interior M) →
    ∀ P : Presentation A G,
    Topology.IsClosedEmbedding (cylinder A) →
    Topology.IsClosedEmbedding (block A) →
    Topology.IsClosedEmbedding (outgoingMap A) →
    (∀ z : Foot p q, cylinder A (A.a z,1) = block A (edge z.1,z.2)) →
    Embedding M P.W (bottom G P) →
    Embedding P.N P.W (topEnd G P) →
    ∀ o, Compatible A o →
    ∃ (w : GEO12.Orientation P.W) (n : GEO12.Orientation P.N),
      EndSign M P.W (bottom G P) P.traceDim o w (-1) ∧
      EndSign P.N P.W (topEnd G P) (P.levelDim ▸ P.traceDim) n w 1

end IndexGeometry.TOP08.Surgery.Rounding
