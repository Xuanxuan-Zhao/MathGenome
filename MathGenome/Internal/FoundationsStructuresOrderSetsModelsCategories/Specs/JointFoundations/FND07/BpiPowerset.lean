import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.PrimeIdeal
import Mathlib.Order.Filter.Ultrafilter.Defs

universe u

namespace Specs.JointFoundations.FND07

def BPI : Prop :=
  ∀ (B : Type u) [BooleanAlgebra B] [Nontrivial B], ∃ I : OrderIdeal B, I.IsPrime

def BPIType := Prop

def extendFilter : Prop :=
  BPI.{u} → ∀ {X : Type u} (F : Filter X), F.NeBot →
    ∃ U : Ultrafilter X, (U : Filter X) ≤ F

def extendFIP : Prop :=
  BPI.{u} → ∀ {X : Type u} (S : Set (Set X)),
    (∀ T ⊆ S, T.Finite → (⋂₀ T).Nonempty) →
    ∃ U : Ultrafilter X, S ⊆ U.sets

end Specs.JointFoundations.FND07
