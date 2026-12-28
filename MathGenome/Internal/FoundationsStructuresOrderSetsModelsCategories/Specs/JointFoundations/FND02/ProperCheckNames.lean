import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallNames

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.ProperCheckNames

/-- The graph is uniform even for nonordinal arguments. -/
def checkCode_type : Prop :=
  ∃ f : TupleForm 3, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → satisfies E choiceAx default → ∀ N : Names.Codes, laws E N →
    ∀ θ Y, satisfies E (SmallNames.regularUncountable 0) ![θ] →
      satisfies E (hLevel 0 1) ![θ,Y] → ∀ [Nonempty (Elem E Y)] (o x : Elem E Y),
        (∃! c, check E N o.val x.val c ∧ E c Y) ∧
        ∀ c : Elem E Y, satisfies (inner E Y) f ![o,x,c] ↔ check E N o.val x.val c.val

end Specs.JointFoundations.FND02.ProperCheckNames
