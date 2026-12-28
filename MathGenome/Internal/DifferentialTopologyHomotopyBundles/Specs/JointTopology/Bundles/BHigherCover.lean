import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Monodromy
import Mathlib.Data.ZMod.Basic

universe u v
namespace JointTopology.Bundles.BHigherCover.Spec
open P202Specs.Topology

def higherType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    {e : E} {b : B} (p : PointedMap E B e b), Covering p.map →
    ∀ n : ℕ, Function.Bijective (higherInduced (n + 1) p)

abbrev injectiveType := CriterionExpected.coveringInducedInjective.{u,v}
abbrev closedLiftType := CriterionExpected.closedLiftCriterion.{u,v}

/-- The sign is zero precisely for loops lifting to loops by closedLiftType.
This applies at any chosen point over the basepoint, including the identity
of a connected double covering of connected Lie groups. -/
def signType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [ConnectedSpace B] [LocallyPathConnectedSpace B]
    {e : E} {b : B} (p : PointedMap E B e b), Covering p.map →
    Nat.card (Fiber p.map b) = 2 →
    ∃ χ : Pi1 B b →* Multiplicative (ZMod 2),
      Function.Surjective χ ∧ χ.ker = p.induced.range

end JointTopology.Bundles.BHigherCover.Spec
