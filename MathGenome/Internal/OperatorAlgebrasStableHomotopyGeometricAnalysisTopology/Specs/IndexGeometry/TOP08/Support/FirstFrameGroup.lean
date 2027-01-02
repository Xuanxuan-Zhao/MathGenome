import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_3

namespace IndexGeometry.TOP08.FirstFrameGroup
open JointTopology.Bundles.Stages.FirstGroup

/-- The group in codimension k = n+1, with its quotient map in either
orientation of the column sphere. The two applications have j = k-1 and j = k. -/
def statement : Prop :=
  ∀ (N j n : ℕ), N = j + (n+2) → 0 < j → 3 ≤ n+1 → Odd (n+1) →
  ∀ x : Frames N j, Nonempty (DegreeCoord n x) ∧
    ∃ e : GroupAt n x ≃* Multiplicative (ZMod 2),
      ∀ (d : DegreeCoord n x) (a : FiberGroup n x),
        (e (inclusion n x a)).toAdd = ((d a).toAdd : ZMod 2)

end IndexGeometry.TOP08.FirstFrameGroup
