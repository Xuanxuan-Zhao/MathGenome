import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DefinitionCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CommuteTypes

open FirstOrder Cardinal JointFoundations.FND03 JointFoundations.FND03.Imaginary
open JointFoundations.FND03.Imaginary.Transfer
universe u v w t

namespace Specs.JointFoundations.FND03.Imaginary.Transfer

/-- Stationarity in the imaginary expansion over a small algebraically closed base. -/
def imagStationary_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    lift.{w} (tau_value L) < lift.{max u v} κ →
    ∀ {A : Set (Point L M)}, HasCardinalLT A κ → closure A = A →
    ∀ {α : Type t} {τ : α → Kind L} {p : Set (Over A τ)}, complete A τ p →
    ∃! q : Global M τ, Extension κ p q

end Specs.JointFoundations.FND03.Imaginary.Transfer
