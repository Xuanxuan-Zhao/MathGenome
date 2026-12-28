import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumeration
import Mathlib.Topology.UnitInterval

namespace JointTopology.Bundles.Expected
open scoped unitInterval
open Set

/-- Each parameter indexes a neighborhood with its own subdivision and strip labels.
The partition is locally finite, subordinate in the closed support sense. -/
def pathPartitionType : Prop :=
  ∀ {X B ι : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {U : ι → Set B}, NumerableCover U → ∀ H : C(X × I, B),
    ∃ (V : X → Set X) (ρ : PartitionOfUnity X X univ),
      ρ.IsSubordinate V ∧ ∀ x, IsOpen (V x) ∧ x ∈ V x ∧
        ∃ (n : ℕ) (t : ℕ → I) (i : Fin n → ι),
          t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
          ∀ k : Fin n, ∀ y ∈ V x, ∀ s ∈ Icc (t k.val) (t (k.val + 1)), H (y, s) ∈ U (i k)

end JointTopology.Bundles.Expected
