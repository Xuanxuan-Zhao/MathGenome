import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereLift

namespace JointTopology.SphereNaturalSpec
open BOrientationSpec BundleOrientationSpec ThomSpec LocalSystems SphereGysinSpec SphereLiftSpec
universe u v w

def naturalType : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Type u} [CommRing R]
    (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
    (A : Maps V g O M)
    (W : VBundle ℝ Y) (j : W.Metric) (B : Orientation W) (N : System.{u,v} R Y)
    (F : Maps W j B N),
    Data V g O M A → Graph V g O M A → Data W j B N F → Graph W j B N F →
      Natural V g O M A W j B N F

end JointTopology.SphereNaturalSpec
