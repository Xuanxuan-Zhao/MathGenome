import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData

namespace Specs.JointFoundations.FND07

universe u

def lower_lawson_equations : Prop :=
  lower_eq_generateFrom.{u} ∧ lawson_eq_generateFrom.{u}

def lawsonClosed_principalLower : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ x : P,
    @IsClosed P (Topology.lawson P) (principalLower x)

def lawsonClosed_principalUpper : Prop :=
  ∀ {P : Type u} [PartialOrder P] (x : P),
    @IsClosed P (Topology.lawson P) (principalUpper x)

def lawsonT1 : Prop :=
  ∀ (P : Type u) [PartialOrder P], IsDcpo P → @T1Space P (Topology.lawson P)

end Specs.JointFoundations.FND07
