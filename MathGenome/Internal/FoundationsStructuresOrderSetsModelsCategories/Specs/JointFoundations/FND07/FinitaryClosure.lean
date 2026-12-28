import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ClosedElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow
import Mathlib.Data.Set.Finite.Basic

open scoped JointFoundations.FND07

namespace Specs.JointFoundations.FND07
universe u

/-- FND07-D01-02, powerset closure assertion with the fixed-point lattice
from ClosedElements. Directed families are nonempty. -/
def finitaryClosureType : Prop :=
  ∀ {X : Type u} (c : ClosureOperator (Set X)),
    (∀ D : Set (Set X), Dir D → c (⋃₀ D) = ⋃₀ (c '' D)) →
    (∀ D : Set c.Closeds, Dir D → (sSup D).val = ⋃₀ (Subtype.val '' D)) ∧
    (∀ C : c.Closeds, OrderCompact C ↔ ∃ F : Set X, F.Finite ∧ c F = C.val) ∧
    IsAlgebraicDcpo c.Closeds

end Specs.JointFoundations.FND07
