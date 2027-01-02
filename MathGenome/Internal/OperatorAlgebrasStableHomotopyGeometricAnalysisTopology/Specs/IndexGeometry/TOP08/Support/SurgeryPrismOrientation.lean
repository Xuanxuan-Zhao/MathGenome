import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bordism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

namespace IndexGeometry.TOP08.Surgery.PrismOrientation
open IndexGeometry.TOP05.BordismSpec Topology
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.RelativeFundamentalClass
open scoped Topology

def productBoxType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ z : LocalGroup ℤ (V n) 0 n, IsGenerator ℤ z →
  ∃ Z : LocalGroup ℤ (V (n+1)) 0 (n+1), IsGenerator ℤ Z ∧
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] (B : Set Y), IsClosed B →
  ∀ (c : Collar B) (f : C(V n,B)) (hf : IsOpenEmbedding f),
  ∃ (p : Interior B) (d : Chart (n+1) (Interior B)) (hp : p ∈ d.source),
    p.val = CollarChart.boxMap c f (NormPrism.center (V n)) ∧
    d p = coordinateOrigin (n+1) ∧
    (∀ᶠ v : V (n+1) in 𝓝 0, ∃ (ht : (1 + v 0)/2 ∈ unitInterval)
        (hx : Fin.tail v ∈ Metric.closedBall (0 : V n) 1),
      (d.symm ⟨v,Set.mem_univ _⟩).val =
        CollarChart.boxMap c f (⟨_,ht⟩,⟨_,hx⟩)) ∧
    ∀ (s : ℤ), IsUnit s → ∀ (o : LocalChoice ℤ (n+1) (Interior B)) (b : LocalChoice ℤ n B),
      b (f 0) = (relativeHomologyFunctor ℤ ℤ n).map
        (EmbeddingLocal.localMap f hf.injective 0) (s • z) →
      (∃ a : relativeHomology ℤ ℤ (chartLocalPair d ⟨p,hp⟩) (n+1 : ℕ),
        (relativeHomologyFunctor ℤ ℤ (n+1 : ℕ)).map (chartInclusion d ⟨p,hp⟩) a = o p ∧
        (relativeHomologyFunctor ℤ ℤ (n+1 : ℕ)).map
          (JointTopology.OrientationSpec.centered d ⟨p,hp⟩) a = (-s) • Z) →
      BoundaryOrientation.IsOutwardInBox ℤ (V n) B c n o b f hf

end IndexGeometry.TOP08.Surgery.PrismOrientation
