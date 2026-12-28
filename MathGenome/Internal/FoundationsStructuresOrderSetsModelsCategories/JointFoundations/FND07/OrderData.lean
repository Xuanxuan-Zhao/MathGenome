import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData

universe u v

namespace JointFoundations.FND07

abbrev ChainOn {P : Type u} [Preorder P] : Set P → Prop :=
  Specs.JointFoundations.FND07.ChainOn (P := P)

abbrev Dir {P : Type u} [Preorder P] : Set P → Prop :=
  Specs.JointFoundations.FND07.Dir (P := P)

abbrev IsJoin {P : Type u} [Preorder P] : Set P → P → Prop :=
  Specs.JointFoundations.FND07.IsJoin (P := P)

abbrev IsMeet {P : Type u} [Preorder P] : Set P → P → Prop :=
  Specs.JointFoundations.FND07.IsMeet (P := P)

abbrev principalLower {P : Type u} [Preorder P] : P → Set P :=
  Specs.JointFoundations.FND07.principalLower (P := P)

abbrev principalUpper {P : Type u} [Preorder P] : P → Set P :=
  Specs.JointFoundations.FND07.principalUpper (P := P)

abbrev Down (P : Type u) [PartialOrder P] : Type u :=
  Specs.JointFoundations.FND07.Down P

abbrev IsDcpo (P : Type u) [PartialOrder P] : Prop :=
  Specs.JointFoundations.FND07.IsDcpo P

abbrev OrderIdeal (P : Type u) [PartialOrder P] : Type u :=
  Specs.JointFoundations.FND07.OrderIdeal P

abbrev OrderFilter (P : Type u) [PartialOrder P] : Type u :=
  Specs.JointFoundations.FND07.OrderFilter P

abbrev LatticeMap (L : Type u) (M : Type v)
    [Lattice L] [Nonempty L] [Lattice M] [Nonempty M] :
    Type (max u v) :=
  Specs.JointFoundations.FND07.LatticeMap L M

abbrev BoundedLatticeMap (L : Type u) (M : Type v)
    [Lattice L] [Lattice M] [BoundedOrder L] [BoundedOrder M] :
    Type (max u v) :=
  Specs.JointFoundations.FND07.BoundedLatticeMap L M

end JointFoundations.FND07
