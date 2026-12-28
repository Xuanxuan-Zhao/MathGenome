import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

universe u v

namespace Specs.JointFoundations.FND07

def wayBelow_union_dir_joinType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P → ∀ x : P,
    let T := {t : P | ∃ y ∈ wayBelowSet x, t ∈ wayBelowSet y}
    Dir T ∧ IsJoin T x

def wayBelow_interpolateType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P → ∀ {a x : P},
    WayBelow a x → ∃ y, WayBelow a y ∧ WayBelow y x

def basisBelow_interpolate_finiteType : Prop :=
  ∀ {P : Type u} [PartialOrder P] {B : Set P}, IsDcpoBasis B →
    ∀ {x : P} {ι : Type v} [Finite ι] (a : ι → P),
      (∀ i, WayBelow (a i) x) → ∃ b ∈ basisBelow B x, ∀ i, WayBelow (a i) b

end Specs.JointFoundations.FND07
