import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallNames

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02.ProperLevelRecognition
open SmallNames

def levelCode_type : Prop :=
  ∃ p : TupleForm 2, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → satisfies E choiceAx default →
    ∀ θ Y, satisfies E (regularUncountable 0) ![θ] →
      satisfies E (hLevel 0 1) ![θ,Y] →
      ∀ k H : Elem E Y,
        (Core.truth (inner E Y) p ![k,H] ↔
          satisfies E (regularUncountable 0) ![k.val] ∧
          satisfies E (hLevel 0 1) ![k.val,H.val]) ∧
        (satisfies E (regularUncountable 0) ![k.val] →
          satisfies E (hLevel 0 1) ![k.val,H.val] →
          ∀ x : Elem E Y, inner E Y x H ↔ satisfies E (memHLevel 0 1) ![x.val,k.val])

end Specs.JointFoundations.FND02.ProperLevelRecognition
