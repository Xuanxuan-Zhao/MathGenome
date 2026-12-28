import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FixedFrame

universe u v

namespace JointFoundations.FND07.Specs

def frameQuotient : Prop :=
  ∀ {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (q : FrameHom L M), Function.Surjective q →
    let r : M → L := fun y => sSup {x | q x ≤ y}
    GaloisConnection q r ∧ Function.RightInverse r q ∧
    ∃ (j : Nucleus L) (e : M ≃o Set.range j),
      ⇑j = r ∘ q ∧ Set.range j = Set.range r ∧
      (∀ y, (e y).val = r y) ∧ (∀ x, e.symm x = q x.val) ∧
      (e : FrameHom M (Set.range j)).comp q = j.restrict ∧
      (e.symm : FrameHom (Set.range j) M).comp j.restrict = q

end JointFoundations.FND07.Specs
