import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Ambient

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z i t
namespace Specs.JointFoundations.FND03

/-- For any formula over the elementary image, compare its interpretation in
the ambient structure with its trace in the smaller model. The ordinal
universe is independent of both structures. -/
def rankGEOver_trace_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}},
    IsSaturated_value L M (ℵ₀ : Cardinal.{0}) → IsSaturated_value L N κ →
    ∀ (e : M ↪ₑ[L] N) {n : ℕ} (X : Set (Fin n → N)), (range e).Definable L X →
    ∀ α : Ordinal.{i}, rankGEOver_value L univ X α ↔
      rankGEOver_value L univ ((fun x : Fin n → M => e ∘ x) ⁻¹' X) α

end Specs.JointFoundations.FND03
