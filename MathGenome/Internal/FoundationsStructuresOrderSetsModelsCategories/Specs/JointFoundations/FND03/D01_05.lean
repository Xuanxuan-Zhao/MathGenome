import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v
namespace Specs.JointFoundations.FND03

def superstabilitySpectrum_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    (Superstable_value T ↔ ∃ μ : Cardinal.{max u v}, ∀ ν ≥ μ, StabilityCardinal_value T ν) ∧
    (Superstable_value T → ∀ (M : Theory.ModelType.{u,v,max u v} T) (B : Set M) (n : ℕ),
      #(TypesOver L B n) ≤ #B + 2 ^ tau_value L)

end Specs.JointFoundations.FND03
