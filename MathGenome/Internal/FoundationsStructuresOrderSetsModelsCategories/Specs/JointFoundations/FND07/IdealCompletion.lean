import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

universe u

namespace Specs.JointFoundations.FND07

open Order.Ideal

def idealDirectedUnionType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (D : Set (OrderIdeal P)), Dir D →
    ∃ I : OrderIdeal P, IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J

def principalIdealEmbeddingType : Prop :=
  ∀ (P : Type u) [PartialOrder P], ∃ e : P ↪o OrderIdeal P, ∀ p, e p = principal p

def idealPrincipalUnionType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (I : OrderIdeal P),
    let D := principal '' (I : Set P)
    Dir D ∧ IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J

def idealCompactIffPrincipalType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (I : OrderIdeal P),
    OrderCompact I ↔ ∃ p : P, I = principal p

def idealAlgebraicType : Prop :=
  ∀ (P : Type u) [PartialOrder P], IsAlgebraicDcpo (OrderIdeal P)

end Specs.JointFoundations.FND07
