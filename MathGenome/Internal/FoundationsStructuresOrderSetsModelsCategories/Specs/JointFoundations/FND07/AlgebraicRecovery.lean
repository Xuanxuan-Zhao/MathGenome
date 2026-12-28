import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

universe u

namespace Specs.JointFoundations.FND07

def compactBelowCofinalType : Prop :=
  ∀ {A : Type u} [PartialOrder A], IsAlgebraicDcpo A → ∀ x : A,
    compactBelow x ⊆ wayBelowSet x ∧
    ∀ a ∈ wayBelowSet x, ∃ k ∈ compactBelow x, a ≤ k

def continuousOfAlgebraicType : Prop :=
  ∀ {A : Type u} [PartialOrder A], IsAlgebraicDcpo A → IsContinuousDcpo A

def algebraicIdealIsoType : Prop :=
  ∀ {A : Type u} [PartialOrder A], IsAlgebraicDcpo A →
    ∃ e : A ≃o OrderIdeal {k : A // OrderCompact k},
      (∀ x k, k ∈ e x ↔ k.val ≤ x) ∧
      ∀ I : OrderIdeal {k : A // OrderCompact k}, IsJoin (Subtype.val '' (I : Set {k : A // OrderCompact k})) (e.symm I)

end Specs.JointFoundations.FND07
