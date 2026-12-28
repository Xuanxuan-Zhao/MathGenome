import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorder

namespace JointTopology.Surgery
open HandleData SurgeryData ReorderData
universe u

/-- TOP02-6.10. The cylinder parametrizes the entire cobordism with
the prescribed incoming marking and the outgoing end as its top. -/
def reducedProductType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
    ∀ P : TwoLayer C k, Matching P.lower P.upper → Nonempty (Cylinder C)

end JointTopology.Surgery
