import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.RoundedIdeals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData

namespace Specs.JointFoundations.FND07
universe u v

def roundedIdealExtensionType : Prop :=
  ∀ {A : Type u} [PartialOrder A] {B : Set A}, IsDcpoBasis B →
    IsDcpo (RoundedIdeal B) ∧
    (∀ D : Set (RoundedIdeal B), Dir D →
      ∃ J : RoundedIdeal B, J.val = {a | ∃ I ∈ D, a ∈ I.val} ∧ IsJoin D J) ∧
    ∃ e : A ≃o RoundedIdeal B,
      (∀ x, (e x).val = basisBelow B x) ∧
      (∀ I, IsJoin I.val (e.symm I)) ∧
      ∀ {E : Type v} [PartialOrder E], IsDcpo E →
        ∀ f : B → E, Monotone f →
          let Ext := fun h : RoundedIdeal B → E =>
            @Continuous _ _ (Topology.scott (RoundedIdeal B) Set.univ)
              (Topology.scott E Set.univ) h ∧ ∀ b : B, h (e b.val) = f b
          ((∃ h, Ext h) ↔ ∀ b : B,
            IsJoin (f '' {a : B | a.val ∈ basisBelow B b.val}) (f b)) ∧
          ∀ h, Ext h →
            (∀ I : RoundedIdeal B, IsJoin (f '' {a : B | a.val ∈ I.val}) (h I)) ∧
            ∀ g, Ext g → g = h

end Specs.JointFoundations.FND07
