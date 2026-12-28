import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM

open P202.Cellular
universe u v

namespace JointTopology.Homotopy.HEM

/-- Labelled Eilenberg–MacLane structures on X in positive degree r + 1. -/
abbrev labelled (A : Type v) [Group A] (r : ℕ) (X : Type u)
    [TopologicalSpace X] [P202.Cellular.CWStructure X] :=
  Spec.Model A r X

/-- The optional one-vertex model without intermediate cells. -/
def sparse {A : Type v} [Group A] {r : ℕ} {X : Type u}
    [TopologicalSpace X] [CWStructure X] (_ : labelled A r X) : Prop :=
  (∃! _ : Cell X 0, True) ∧ ∀ j : ℕ, 0 < j → j < r + 1 → IsEmpty (Cell X j)

end JointTopology.Homotopy.HEM
