import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereLift

namespace JointTopology.SphereProjectionSpec
open BOrientationSpec BundleOrientationSpec LocalSystems SphereGysinSpec SphereLiftSpec
universe u v w

def projectionType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] {R : Type u} [CommRing R]
    (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
    (A : Maps V g O M), Data V g O M A → Graph V g O M A → Projection V g O M A

end JointTopology.SphereProjectionSpec
