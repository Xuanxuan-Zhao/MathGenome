import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Infinitary

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

/-- The sole free variable denotes the arbitrary set k. The compactness
predicate includes strong inaccessibility. -/
def weakCompactTree_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ k : M,
    (satisfies E (Inf.weaklyCompact ()) (fun _ => k) ↔
      satisfies E (stronglyInaccessible ()) (fun _ => k) ∧
      satisfies E (treeProperty ()) (fun _ => k)) ∧
    (satisfies E (Inf.weaklyCompact ()) (fun _ => k) →
      satisfies E (mahlo ()) (fun _ => k))

end Specs.JointFoundations.FND02
