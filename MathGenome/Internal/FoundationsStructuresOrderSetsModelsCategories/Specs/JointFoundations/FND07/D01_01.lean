import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData
import Mathlib.Topology.Bases

universe u

namespace Specs.JointFoundations.FND07

def d01_wayBelow_leType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ {a x : P}, WayBelow a x → a ≤ x

def d01_wayBelow_monoType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ {l a x v : P},
    l ≤ a → WayBelow a x → x ≤ v → WayBelow l v

def d01_interpolateType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P → ∀ {a x : P},
    WayBelow a x → ∃ y, WayBelow a y ∧ WayBelow y x

def d01_finiteType : Prop :=
  ∀ {P : Type u} [PartialOrder P] {B : Set P}, IsDcpoBasis B →
    ∀ {x : P} {n : ℕ} (a : Fin n → P), (∀ i, WayBelow (a i) x) →
      ∃ b ∈ basisBelow B x, ∀ i, WayBelow (a i) b

def isOpen_wayAboveSetType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P → ∀ a : P,
    @IsOpen P (Topology.scott P Set.univ) (wayAboveSet a)

def scottBasis_of_dcpoBasisType : Prop :=
  ∀ {P : Type u} [PartialOrder P] {B : Set P}, IsDcpoBasis B →
    @TopologicalSpace.IsTopologicalBasis P (Topology.scott P Set.univ) (wayAboveSet '' B)

end Specs.JointFoundations.FND07
