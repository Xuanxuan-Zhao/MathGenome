import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.CoreData
open HandleData Set Topology
universe u v

def Strong {Z : Type*} [TopologicalSpace Z] (A : Set Z)
    (H : unitInterval × Z → Z) : Prop :=
  Continuous H ∧ (∀ z, H (0,z) = z) ∧ (∀ z, H (1,z) ∈ A) ∧
    ∀ t z, z ∈ A → H (t,z) = z

/-- Use the underlying topological gluing data also for an unrounded attachment. -/
def coreDeformation : Prop :=
  ∀ k q : ℕ, ∃ H : unitInterval × Handle k q → Handle k q,
    Strong (range wall ∪ core k q) H ∧
    ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
      (old : X → Y) (block : Handle k q → Y),
      IsEmbedding block → IsQuotientMap (Sum.elim old block) →
      (∀ p, block p ∈ range old ↔ p ∈ range wall) →
      ∃ G : unitInterval × Y → Y,
        Strong (range old ∪ block '' core k q) G ∧
        (∀ t x, G (t, old x) = old x) ∧
        ∀ t p, G (t, block p) = block (H (t,p))

end JointTopology.CoreData
