import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceFrames

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointTopology.HandleData IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
open SmoothManifolds.OrientationData JointTopology.Surgery.TraceCharts
namespace IndexGeometry.TOP08.Surgery.Rounding.CenterSigns

variable {M : Geometry.Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
    (P : Presentation A G)

def Fits (o : GEO12.Orientation M) (s : ∀ x, DeterminantRay P.W.presentation (bottom G P x)) :
    Prop :=
  ∀ (x : M) (b : Frame M x) (v : Tangent P.W (bottom G P x)), Outward P.W _ v →
    ∃ a : Frame P.W (bottom G P x), a (Fin.cast P.traceDim.symm 0) = v ∧
      (∀ i : Fin M.dim, a (Fin.cast P.traceDim.symm i.succ) =
        mfderiv M.model P.W.model (bottom G P) x (b i)) ∧
      (IsPositive (s x) (exteriorPower.ιMulti ℝ P.W.dim (fun i => GEO12.Atlas.tangentEquiv P.W (bottom G P x) (a i))) ↔ o.sign x b = -1)

def CenterComparison : Prop :=
  ∀ {M : Geometry.Space} {p q : ℕ} (A : Datum M p q) (G : Germs A),
    (∀ z, 0 < z.2.val → G.radial z ∉ range A.a) →
    (∀ z, G.radial z ∈ M.model.interior M) →
    ∀ P : Presentation A G,
    Topology.IsClosedEmbedding (cylinder A) →
    Topology.IsClosedEmbedding (block A) →
    Topology.IsClosedEmbedding (outgoingMap A) →
    (∀ z : Foot p q, cylinder A (A.a z,1) = block A (edge z.1,z.2)) →
    Embedding M P.W (bottom G P) → ∀ o, Compatible A o → p = 0 →
    ∀ (l : ∀ z, DeterminantRay P.W.presentation (P.body (cylinder A z)))
      (r : ∀ z, DeterminantRay P.W.presentation (P.body (block A z))),
    Along P.W.presentation (P.body ∘ cylinder A) l →
    Along P.W.presentation (P.body ∘ block A) r →
    Fits P o (fun x => l (x,0)) →
    ∀ x y : S p, x ≠ y →
    HEq (l (core A x,1)) (r (edge x,center q)) →
    HEq (l (core A y,1)) (r (edge y,center q))

end IndexGeometry.TOP08.Surgery.Rounding.CenterSigns
