import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney

namespace JointTopology.Contracts
open SmoothManifolds ModelData RegularLevelData FiniteRegularityData DoubleData
universe u

/-- The tangent images are computed in arbitrary source charts and the
global identity chart of the Euclidean target. -/
def goodImmersion {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (T : Manifold (2*m) .euclidean (Euclidean (2*m)))
    (g : SmoothMaps S T) : Prop :=
  IsSmoothImmersion S T g.val ∧ TripleFree g.val ∧
  Set.Finite {p : M × M | DoublePair g.val p.1 p.2} ∧
  ∀ x y, DoublePair g.val x y →
    ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
    ∀ d ∈ S.smoothStructure.val, y ∈ d.source →
      IsCompl (LinearMap.range (coordinateDerivative c g.val x).toLinearMap)
        (LinearMap.range (coordinateDerivative d g.val y).toLinearMap)

def transverseDoublePointsType : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), IsClosedManifold S →
    (∃ T : Manifold (2*m) .euclidean (Euclidean (2*m)), HasStandardEuclideanChart T ∧
      ∃ g : SmoothMaps S T, goodImmersion S T g) ∧
    ∀ T : Manifold (2*m) .euclidean (Euclidean (2*m)), HasStandardEuclideanChart T →
    ∀ f : SmoothMaps S T, IsSmoothImmersion S T f.val →
    ∀ U ∈ @nhds _ (smoothTopology S T) f, ∃ g ∈ U, goodImmersion S T g

end JointTopology.Contracts
