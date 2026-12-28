import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoin
import Mathlib.Topology.UnitInterval

namespace JointTopology.Bundles.Expected
universe u

def reindexHomotopy : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] (f : ℕ+ → ℕ+),
    StrictMono f → (∀ j, j ≤ f j) →
    ∃ H : C(unitInterval × EG G, EG G),
      (∀ x, H (0, x) = x) ∧
      (∀ x j, (H (1, x)).weight (f j) = x.weight j) ∧
      (∀ x i, i ∉ Set.range f → (H (1, x)).weight i = 0) ∧
      (∀ x j (h : 0 < x.weight j) (k : 0 < (H (1, x)).weight (f j)),
        (H (1, x)).label (f j) k = x.label j h) ∧
      (∀ t x g, H (t, (EG.action G).act x g) = (EG.action G).act (H (t, x)) g)

end JointTopology.Bundles.Expected
