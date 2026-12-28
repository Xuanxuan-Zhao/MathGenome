import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

universe u

namespace JointFoundations.FND07

abbrev WayBelow {P : Type u} [PartialOrder P] : P → P → Prop :=
  Specs.JointFoundations.FND07.WayBelow (P := P)

abbrev wayBelowSet {P : Type u} [PartialOrder P] : P → Set P :=
  Specs.JointFoundations.FND07.wayBelowSet (P := P)

abbrev wayAboveSet {P : Type u} [PartialOrder P] : P → Set P :=
  Specs.JointFoundations.FND07.wayAboveSet (P := P)

abbrev IsContinuousDcpo (P : Type u) [PartialOrder P] : Prop :=
  Specs.JointFoundations.FND07.IsContinuousDcpo P

abbrev basisBelow {P : Type u} [PartialOrder P] : Set P → P → Set P :=
  Specs.JointFoundations.FND07.basisBelow (P := P)

abbrev IsDcpoBasis {P : Type u} [PartialOrder P] : Set P → Prop :=
  Specs.JointFoundations.FND07.IsDcpoBasis (P := P)

abbrev OrderCompact {P : Type u} [PartialOrder P] : P → Prop :=
  Specs.JointFoundations.FND07.OrderCompact (P := P)

abbrev compactBelow {P : Type u} [PartialOrder P] : P → Set P :=
  Specs.JointFoundations.FND07.compactBelow (P := P)

abbrev IsAlgebraicDcpo (P : Type u) [PartialOrder P] : Prop :=
  Specs.JointFoundations.FND07.IsAlgebraicDcpo P

end JointFoundations.FND07
